/-
Tests for finite length filtrations of a complex and the grading they give to its elements.
-/
import Canon.Homology.FiniteFiltration
import Canon.Homology.SpectralSequence.Sanity
import Canon.Khovanov.Lee.Sanity
import Canon.Khovanov.Rasmussen.Sanity
import Canon.Lemmas.Filtration.Basic
import Canon.Lemmas.Filtration.Gradings
import Canon.Lemmas.Filtration.GradedComplex
import Canon.Lemmas.FilteredModule.Models
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for `FilteredComplex.FiniteLengthFiltration` and its grading

* General facts: an element lies in a term exactly when its components do; the zero element has
  no grading; every nonzero element has exactly one, the greatest index of a term containing it
  and the least grading of its components, and it lies between the two ends; the differential
  does not lower the grading; the grading of a sum and of a multiple; the ends that occur.
* The source's notion back: a chain `0 = C n ⊆ ⋯ ⊆ C m = C` of subcomplexes of a chain complex
  is the same as a finite length filtration with the ends `m` and `n`.
* A subspace of the elements that does not contain the components of its elements is no term.
* Filtered maps and homology: a filtered chain map of degree `n` raises the grading by at least
  `n`; a finite length filtration induces one on homology, the grading of a class is the greatest
  grading of its cycles, the induced maps are filtered of the same degree, and the spectral
  sequence converges to the quotients of the induced filtration.
* The model `kinkComplex`: the Lee complex of a diagram of the unknot with one positive crossing
  with its `q`-filtration, the gradings of its generators and of its two homology classes.
* Lee's complex of any diagram with its `q`-filtration and Lee homology with the induced
  filtration: the gradings `1` and `-1` of the two classes of the unknot, and the grading of the
  class of a canonical cycle of a positive diagram of a knot.
-/

namespace FilteredComplex.FiniteLengthFiltration.Sanity

open CategoryTheory DirectSum

universe u v w

/-! ### General facts -/

section General

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
  {K : HomologicalComplex (ModuleCat.{v} R) c}

/-- An element lies in the term `C k` exactly when each of its components does. -/
theorem mem_totalTerm_iff (C : FiniteLengthFiltration K) (k : ℤ) (x : ⨁ i, K.X i) :
    x ∈ C.totalTerm k ↔ ∀ i, x i ∈ C.term k i :=
  mem_componentwise

/-- An element of one chain group lies in the term `C k` exactly when it lies in the submodule
of that term in its degree. -/
theorem lof_mem_totalTerm_iff [DecidableEq ι] (C : FiniteLengthFiltration K) (k : ℤ) (i : ι)
    (y : K.X i) :
    DirectSum.lof R ι (fun i => K.X i) i y ∈ C.totalTerm k ↔ y ∈ C.term k i :=
  lof_mem_componentwise_iff

/-- The terms, as sets of elements of the complex, decrease. -/
theorem totalTerm_antitone (C : FiniteLengthFiltration K) : Antitone C.totalTerm :=
  fun _ _ h => componentwise_mono (C.antitone h)

/-- Up to the first index every term is the whole complex. -/
theorem totalTerm_eq_top_of_le_lower (C : FiniteLengthFiltration K) (k : ℤ) (hk : k ≤ C.lower) :
    C.totalTerm k = ⊤ :=
  top_le_iff.mp ((componentwise_top (X := fun i => K.X i)).ge.trans
    (componentwise_mono (C.term_lower ▸ C.antitone hk)))

/-- From the last index on every term is zero. -/
theorem totalTerm_eq_bot_of_upper_le (C : FiniteLengthFiltration K) (k : ℤ) (hk : C.upper ≤ k) :
    C.totalTerm k = ⊥ :=
  le_bot_iff.mp ((componentwise_mono (C.term_upper ▸ C.antitone hk)).trans
    (componentwise_bot (X := fun i => K.X i)).le)

/-- The zero element has no grading. -/
theorem not_hasGrading_zero_element (C : FiniteLengthFiltration K) (k : ℤ) :
    ¬ C.HasGrading 0 k :=
  not_hasGrading_zero k

/-- Every nonzero element has a grading. -/
theorem exists_hasGrading_of_ne_zero (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i)
    (hx : x ≠ 0) : ∃ k, C.HasGrading x k :=
  exists_hasGrading (totalTerm_antitone C) (totalTerm_eq_top_of_le_lower C C.lower le_rfl)
    (totalTerm_eq_bot_of_upper_le C C.upper le_rfl) hx

/-- An element has at most one grading. -/
theorem hasGrading_unique (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i) (k l : ℤ)
    (hk : C.HasGrading x k) (hl : C.HasGrading x l) : k = l :=
  HasGrading.unique (totalTerm_antitone C) hk hl

/-- The grading of an element lies between the two ends: `m ≤ k < n`. -/
theorem lower_le_and_lt_upper (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i) (k : ℤ)
    (h : C.HasGrading x k) : C.lower ≤ k ∧ k < C.upper :=
  HasGrading.bounds (totalTerm_antitone C) (totalTerm_eq_top_of_le_lower C C.lower le_rfl)
    (totalTerm_eq_bot_of_upper_le C C.upper le_rfl) h

/-- The grading of an element is the greatest index of a term that contains all its
components. -/
theorem hasGrading_iff_isGreatest_index (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i)
    (k : ℤ) : C.HasGrading x k ↔ IsGreatest {l | ∀ i, x i ∈ C.term l i} k := by
  simp only [← mem_totalTerm_iff]
  exact hasGrading_iff_isGreatest (totalTerm_antitone C)

/-- An element has grading `k` when all its components lie in `C k` and one of them does not lie
in `C (k + 1)`. -/
theorem hasGrading_iff_components (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i) (k : ℤ) :
    C.HasGrading x k ↔ (∀ i, x i ∈ C.term k i) ∧ ∃ i, x i ∉ C.term (k + 1) i := by
  refine and_congr (mem_totalTerm_iff C k x) ?_
  rw [mem_totalTerm_iff, not_forall]

/-- On an element of one chain group the grading is that of the filtration of this chain
group. -/
theorem hasGrading_lof_iff [DecidableEq ι] (C : FiniteLengthFiltration K) (i : ι) (y : K.X i)
    (k : ℤ) : C.HasGrading (DirectSum.lof R ι (fun i => K.X i) i y) k ↔
      FilteredComplex.HasGrading (fun l => C.term l i) y k :=
  and_congr (lof_mem_totalTerm_iff C k i y) (not_congr (lof_mem_totalTerm_iff C (k + 1) i y))

/-- The grading of a sum of elements of different degrees is the least of their gradings: an
element of grading `k` has no component of lower grading and one of grading `k`. -/
theorem isLeast_of_hasGrading (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i) (k : ℤ)
    (h : C.HasGrading x k) :
    IsLeast {l | ∃ i, FilteredComplex.HasGrading (fun l => C.term l i) (x i) l} k := by
  obtain ⟨h1, i, h2⟩ := (hasGrading_iff_components C x k).mp h
  refine ⟨⟨i, h1 i, h2⟩, ?_⟩
  rintro l ⟨j, hj⟩
  exact (HasGrading.mem_iff (fun _ _ hab => C.antitone hab j) hj).mp (h1 j)

/-- The terms are subcomplexes: the differential of an element of `C k` lies in `C k`. -/
theorem map_mem_term (C : FiniteLengthFiltration K) (k : ℤ) (i j : ι) (y : K.X i)
    (hy : y ∈ C.term k i) : (K.d i j).hom y ∈ C.term k j :=
  C.map_le k i j (Submodule.mem_map_of_mem hy)

/-- The differential does not lower the grading. -/
theorem le_of_hasGrading_differential [DecidableEq ι] (C : FiniteLengthFiltration K) (i j : ι)
    (y : K.X i) (k l : ℤ) (hy : C.HasGrading (DirectSum.lof R ι (fun i => K.X i) i y) k)
    (hdy : C.HasGrading (DirectSum.lof R ι (fun i => K.X i) j ((K.d i j).hom y)) l) : k ≤ l :=
  (HasGrading.mem_iff (totalTerm_antitone C) hdy).mp ((lof_mem_totalTerm_iff C k j _).mpr
    (map_mem_term C k i j y ((lof_mem_totalTerm_iff C k i y).mp hy.1)))

/-- The sum of two elements of different gradings has the smaller of the two gradings. -/
theorem hasGrading_add_of_lt (C : FiniteLengthFiltration K) (x y : ⨁ i, K.X i) (k l : ℤ)
    (hx : C.HasGrading x k) (hy : C.HasGrading y l) (hkl : k < l) : C.HasGrading (x + y) k := by
  have hy' : y ∈ C.totalTerm (k + 1) := totalTerm_antitone C (by omega : k + 1 ≤ l) hy.1
  refine ⟨Submodule.add_mem _ hx.1 (totalTerm_antitone C (by omega : k ≤ k + 1) hy'),
    fun h => hx.2 ?_⟩
  have := Submodule.sub_mem _ h hy'
  rwa [add_sub_cancel_right] at this

/-- The grading of a sum is at least the smaller of the gradings of the summands. -/
theorem min_le_of_hasGrading_add (C : FiniteLengthFiltration K) (x y : ⨁ i, K.X i) (k l n : ℤ)
    (hx : C.HasGrading x k) (hy : C.HasGrading y l) (hxy : C.HasGrading (x + y) n) :
    min k l ≤ n :=
  (HasGrading.mem_iff (totalTerm_antitone C) hxy).mp
    (Submodule.add_mem _ (totalTerm_antitone C (min_le_left k l) hx.1)
      (totalTerm_antitone C (min_le_right k l) hy.1))

/-- Multiplying by a unit of the ring does not change the grading. -/
theorem hasGrading_unit_smul_iff (C : FiniteLengthFiltration K) (r : R) (hr : IsUnit r)
    (x : ⨁ i, K.X i) (k : ℤ) : C.HasGrading (r • x) k ↔ C.HasGrading x k :=
  hasGrading_smul_iff hr

/-- The ends that occur: the complex has a finite length filtration `0 = C b ⊆ ⋯ ⊆ C a = K`
with first index `a` and last index `b` exactly when `a < b`, or `a = b` and all chain groups
are zero. -/
theorem exists_lower_eq_and_upper_eq_iff (a b : ℤ) :
    (∃ C : FiniteLengthFiltration K, C.lower = a ∧ C.upper = b) ↔
      a < b ∨ a = b ∧ ∀ i, Subsingleton (K.X i) := by
  constructor
  · rintro ⟨C, rfl, rfl⟩
    rcases C.lower_le_upper.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, fun i => subsingleton_of_forall_eq 0 fun x => ?_⟩
      have hi : (⊤ : Submodule R (K.X i)) = ⊥ :=
        (congrFun C.term_lower i).symm.trans (h.symm ▸ congrFun C.term_upper i)
      exact (Submodule.mem_bot R).mp (hi ▸ Submodule.mem_top)
  · rintro (h | ⟨rfl, h⟩)
    · refine ⟨⟨a, b, h.le, fun k => if k ≤ a then ⊤ else ⊥, fun k l hkl => ?_, fun k i j => ?_,
        ?_, ?_⟩, rfl, rfl⟩
      · show (if l ≤ a then (⊤ : ∀ i, Submodule R (K.X i)) else ⊥) ≤ if k ≤ a then ⊤ else ⊥
        split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
      · split_ifs
        · exact le_top
        · simp
      · simp
      · simp [not_le.mpr h]
    · exact ⟨⟨a, a, le_rfl, fun _ => ⊤, fun _ _ _ => le_rfl, fun _ _ _ => le_top, rfl,
        funext fun i => haveI := h i; Subsingleton.elim _ _⟩, rfl, rfl⟩

/-- Without finite length an element need not have a grading: for the constant family, equal to
the whole module at every index, no element has one. -/
theorem not_hasGrading_const_top {M : Type v} [AddCommGroup M] [Module R M] (x : M) (k : ℤ) :
    ¬ FilteredComplex.HasGrading (fun _ : ℤ => (⊤ : Submodule R M)) x k :=
  fun h => h.2 Submodule.mem_top

/-- The source's notion back. A chain of subcomplexes `0 = S n ⊆ S (n - 1) ⊆ ⋯ ⊆ S m = C` of a
chain complex `C`, each given in every degree `i` and carried by the differential from degree
`i` into degree `i - 1`, is the part between the two ends of exactly one finite length
filtration of `C` with the ends `m` and `n`. -/
theorem existsUnique_of_chain {A : ChainComplex (ModuleCat.{v} R) ℤ} (m n : ℤ) (hmn : m ≤ n)
    (S : ℤ → ∀ i, Submodule R (A.X i)) (hS : ∀ k, m ≤ k → k < n → S (k + 1) ≤ S k)
    (hd : ∀ k, m ≤ k → k ≤ n → ∀ i, (S k i).map (A.d i (i - 1)).hom ≤ S k (i - 1))
    (hm : S m = ⊤) (hn : S n = ⊥) :
    ∃! C : FiniteLengthFiltration A,
      C.lower = m ∧ C.upper = n ∧ ∀ k, m ≤ k → k ≤ n → C.term k = S k := by
  have hext : ∀ C C' : FiniteLengthFiltration A, C.lower = C'.lower → C.upper = C'.upper →
      C.term = C'.term → C = C' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl
    rfl
  refine ⟨⟨m, n, hmn, fun k => S (max m (min n k)), ?_, fun k i j => ?_, ?_, ?_⟩,
    ⟨rfl, rfl, fun k h1 h2 => ?_⟩, ?_⟩
  · refine antitone_int_of_succ_le fun k => ?_
    by_cases hk : m ≤ k ∧ k < n
    · rw [show max m (min n (k + 1)) = k + 1 by omega, show max m (min n k) = k by omega]
      exact hS k hk.1 hk.2
    · rw [show max m (min n (k + 1)) = max m (min n k) by omega]
  · by_cases hij : (ComplexShape.down ℤ).Rel i j
    · obtain rfl : j = i - 1 := by
        have : j + 1 = i := hij
        omega
      exact hd _ (by omega) (by omega) i
    · rw [A.shape i j hij, ModuleCat.hom_zero, Submodule.map_zero]
      exact bot_le
  · show S (max m (min n m)) = ⊤
    rw [show max m (min n m) = m by omega, hm]
  · show S (max m (min n n)) = ⊥
    rw [show max m (min n n) = n by omega, hn]
  · show S (max m (min n k)) = S k
    rw [show max m (min n k) = k by omega]
  · rintro C ⟨hl, hu, hC⟩
    refine hext _ _ hl hu (funext fun k => ?_)
    show C.term k = S (max m (min n k))
    rcases le_total k m with hkm | hkm
    · rw [show max m (min n k) = m by omega, hm]
      exact top_le_iff.mp (C.term_lower ▸ C.antitone (hl ▸ hkm))
    rcases le_total k n with hkn | hkn
    · rw [show max m (min n k) = k by omega]
      exact hC k hkm hkn
    · rw [show max m (min n k) = n by omega, hn]
      exact le_bot_iff.mp (C.term_upper ▸ C.antitone (hu ▸ hkn))

/-- A module with an endomorphism of square zero is a complex of the shape
`ComplexShape.refl Unit`, and its finite length filtrations are the decreasing families of
submodules that the endomorphism carries into themselves, with a term that is the whole module
and a later one that is zero. -/
theorem exists_refl_iff (A : HomologicalComplex (ModuleCat.{v} R) (ComplexShape.refl Unit))
    (F : ℤ → Submodule R (A.X ())) :
    (∃ C : FiniteLengthFiltration A, ∀ k, C.term k () = F k) ↔
      Antitone F ∧ (∀ k, (F k).map (A.d () ()).hom ≤ F k) ∧
        ∃ m n, m ≤ n ∧ F m = ⊤ ∧ F n = ⊥ := by
  constructor
  · rintro ⟨C, hC⟩
    obtain rfl : F = fun k => C.term k () := funext fun k => (hC k).symm
    exact ⟨fun k l h => C.antitone h (), fun k => C.map_le k () (), C.lower, C.upper,
      C.lower_le_upper, congrFun C.term_lower (), congrFun C.term_upper ()⟩
  · rintro ⟨hF, hd, m, n, hmn, hm, hn⟩
    exact ⟨⟨m, n, hmn, fun k _ => F k, fun _ _ h _ => hF h, fun k _ _ => hd k,
      funext fun _ => hm, funext fun _ => hn⟩, fun _ => rfl⟩

end General

/-! ### Elements of several degrees -/

section Components

/-- The complex with the rational numbers in every degree and zero differential. -/
noncomputable def rationalComplex : ChainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0

/-- The number `1` in the chain group of degree `i` of `rationalComplex`. -/
noncomputable def rationalUnit (i : ℤ) : rationalComplex.X i := (1 : ℚ)

/-- Non-example. The line spanned by the sum of the units of degrees `0` and `1` is carried into
itself by the zero differential, but it is not a subcomplex: it is no term of any finite length
filtration of `rationalComplex`. -/
theorem span_mixed_ne_totalTerm (C : FiniteLengthFiltration rationalComplex) (k : ℤ) :
    C.totalTerm k ≠ Submodule.span ℚ
      {DirectSum.lof ℚ ℤ (fun i => rationalComplex.X i) 0 (rationalUnit 0) +
        DirectSum.lof ℚ ℤ (fun i => rationalComplex.X i) 1 (rationalUnit 1)} := by
  set v : ⨁ i, rationalComplex.X i :=
    DirectSum.lof ℚ ℤ (fun i => rationalComplex.X i) 0 (rationalUnit 0) +
      DirectSum.lof ℚ ℤ (fun i => rationalComplex.X i) 1 (rationalUnit 1) with hv
  intro h
  have h0 : DirectSum.lof ℚ ℤ (fun i => rationalComplex.X i) 0 (v 0) ∈ C.totalTerm k := by
    rw [lof_mem_totalTerm_iff]
    exact (mem_totalTerm_iff C k v).mp (h ▸ Submodule.mem_span_singleton_self v) 0
  rw [h, Submodule.mem_span_singleton] at h0
  obtain ⟨a, ha⟩ := h0
  have e0 := congrArg (fun x : ⨁ i, rationalComplex.X i => x 0) ha
  have e1 := congrArg (fun x : ⨁ i, rationalComplex.X i => x 1) ha
  simp only [hv, DirectSum.smul_apply, DirectSum.add_apply, DirectSum.lof_eq_of] at e0 e1
  rw [DirectSum.of_eq_of_ne (β := fun i => rationalComplex.X i) 0 1 _ (by norm_num)] at e1
  rw [DirectSum.of_eq_of_ne (β := fun i => rationalComplex.X i) 1 0 (rationalUnit 1)
    (by norm_num)] at e0
  simp only [DirectSum.of_eq_same, zero_add, add_zero] at e0 e1
  rw [DirectSum.of_eq_of_ne (β := fun i => rationalComplex.X i) 0 1 _ (by norm_num)] at e1
  have e1' : a * 1 = (0 : ℚ) := e1
  have e0' : a * 1 = (1 : ℚ) := e0
  rw [e1'] at e0'
  exact zero_ne_one e0'

end Components

/-! ### The total complex and the spectral sequence -/

section Total

variable {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι] {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c)

/-- The differential of `K` on its elements: the endomorphism of the direct sum of the chain
groups that is `K.d i (c.next i)` on the summand `K.X i`. -/
noncomputable def totalDifferential : (⨁ i, K.X i) →ₗ[R] ⨁ i, K.X i :=
  totalDiff c.next fun i => (K.d i (c.next i)).hom

/-- The differential on the elements squares to zero. -/
theorem totalDifferential_comp_totalDifferential :
    totalDifferential K ∘ₗ totalDifferential K = 0 :=
  totalDiff_comp_self c.next (fun i => (K.d i (c.next i)).hom) fun i => by
    rw [← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]

variable {K}

/-- The terms, as sets of elements, are carried into themselves by the differential. -/
theorem map_totalDifferential_totalTerm_le (C : FiniteLengthFiltration K) (k : ℤ) :
    (C.totalTerm k).map (totalDifferential K) ≤ C.totalTerm k :=
  map_totalDiff_componentwise_le c.next _ fun i => C.map_le k i (c.next i)

/-- The spectral sequence of a finite length filtration converges, and the group that survives
at the index `p`, the term `E_∞^p`, is the quotient `S p / S (p + 1)` of consecutive terms of
the filtration `S` induced on the homology. -/
theorem converges_and_pageInfty_equiv (C : FiniteLengthFiltration K) :
    Converges (totalDifferential K) (totalDifferential K) C.totalTerm C.totalTerm C.totalTerm ∧
      ∀ p : ℤ, Nonempty (pageInfty (totalDifferential K) (totalDifferential K) C.totalTerm
          C.totalTerm C.totalTerm p ≃ₗ[R]
        (↥(inducedFiltration (totalDifferential K) C.totalTerm p) ⧸
          (inducedFiltration (totalDifferential K) C.totalTerm (p + 1)).submoduleOf
            (inducedFiltration (totalDifferential K) C.totalTerm p))) := by
  have hmap : ∀ p, C.totalTerm p ≤ (C.totalTerm p).comap (totalDifferential K) := fun p x hx =>
    map_totalDifferential_totalTerm_le C p (Submodule.mem_map_of_mem hx)
  have hex : ⨆ t, C.totalTerm t = ⊤ := eq_top_iff.mpr
    (totalTerm_eq_top_of_le_lower C C.lower le_rfl ▸ le_iSup C.totalTerm C.lower)
  have hconv : Converges (totalDifferential K) (totalDifferential K) C.totalTerm C.totalTerm
      C.totalTerm :=
    FilteredComplex.Sanity.converges_of_exhaustive_of_bounded _ _ _ _ _
      (totalDifferential_comp_totalDifferential K) (totalTerm_antitone C) (totalTerm_antitone C)
      (totalTerm_antitone C) hmap hmap hex (totalTerm_eq_bot_of_upper_le C C.upper le_rfl)
  refine ⟨hconv, fun p => ?_⟩
  obtain ⟨e, -⟩ := hconv.2 p
  obtain ⟨e'⟩ := FilteredComplex.Sanity.grHomology_equiv_inducedFiltration
    (totalDifferential K) C.totalTerm (totalTerm_antitone C) p
  exact ⟨e.trans e'⟩

end Total

/-! ### Filtered maps of degree `n` and the induced filtration on homology -/

section Maps

variable {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι] {c : ComplexShape ι}
  {K K' : HomologicalComplex (ModuleCat.{v} R) c}

omit [DecidableEq ι] in
/-- A filtered map of degree `n`, a chain map `f` with `f (C k) ⊆ C' (k + n)` for all `k`,
raises the grading by at least `n`. -/
theorem add_le_of_hasGrading_map (C : FiniteLengthFiltration K) (C' : FiniteLengthFiltration K')
    (f : K ⟶ K') (n : ℤ) (hf : ∀ k i, (C.term k i).map (f.f i).hom ≤ C'.term (k + n) i)
    (x : ⨁ i, K.X i) (k l : ℤ) (hx : C.HasGrading x k)
    (hfx : C'.HasGrading (DirectSum.lmap (fun i => (f.f i).hom) x) l) : k + n ≤ l :=
  (HasGrading.mem_iff (totalTerm_antitone C') hfx).mp <| (mem_totalTerm_iff C' _ _).mpr fun i =>
    by
      rw [DirectSum.lmap_apply]
      exact hf k i (Submodule.mem_map_of_mem ((mem_totalTerm_iff C k x).mp hx.1 i))

variable (K) in
/-- The homology of `K` in all degrees, as a complex with zero differential. -/
noncomputable def homologyComplex : HomologicalComplex (ModuleCat.{v} R) c where
  X i := K.homology i
  d _ _ := 0

/-- The classes of degree `i` that have a representative cycle in the term `C k`. -/
noncomputable def homologyTerm (C : FiniteLengthFiltration K) (k : ℤ) (i : ι) :
    Submodule R (K.homology i) :=
  ((C.term k i).comap (K.iCycles i).hom).map (K.homologyπ i).hom

omit [DecidableEq ι] in
/-- The filtration induced on homology by a finite length filtration, whose term of index `k`
consists of the classes with a representative in `C k`, is a finite length filtration of the
homology with the same two ends. -/
theorem exists_term_eq_homologyTerm (C : FiniteLengthFiltration K) :
    ∃ S : FiniteLengthFiltration (homologyComplex K),
      S.lower = C.lower ∧ S.upper = C.upper ∧ ∀ k i, S.term k i = homologyTerm C k i := by
  refine ⟨⟨C.lower, C.upper, C.lower_le_upper, fun k i => homologyTerm C k i,
    fun k l h i => Submodule.map_mono (Submodule.comap_mono (C.antitone h i)),
    fun k i j => ?_, funext fun i => ?_, funext fun i => ?_⟩, rfl, rfl, fun _ _ => rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact zero_mem (homologyTerm C k j)
  · show homologyTerm C C.lower i = ⊤
    rw [homologyTerm, C.term_lower, Pi.top_apply, Submodule.comap_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  · show homologyTerm C C.upper i = ⊥
    rw [homologyTerm, C.term_upper, Pi.bot_apply, Submodule.comap_bot,
      LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance),
      Submodule.map_bot]

/-- For the induced filtration, the grading of a homology class is the greatest grading of a
cycle that represents it. -/
theorem isGreatest_of_hasGrading_class (C : FiniteLengthFiltration K)
    (S : FiniteLengthFiltration (homologyComplex K))
    (hS : ∀ k i, S.term k i = homologyTerm C k i) (i : ι) (ξ : K.homology i) (l : ℤ)
    (hξ : S.HasGrading (DirectSum.lof R ι (fun i => (homologyComplex K).X i) i ξ) l) :
    IsGreatest {k | ∃ z : K.cycles i, (K.homologyπ i).hom z = ξ ∧
      C.HasGrading (DirectSum.lof R ι (fun i => K.X i) i ((K.iCycles i).hom z)) k} l := by
  have hξ' := (hasGrading_lof_iff S i ξ l).mp hξ
  constructor
  · obtain ⟨z, hz, hzξ⟩ : ξ ∈ homologyTerm C l i := hS l i ▸ hξ'.1
    refine ⟨z, hzξ, (lof_mem_totalTerm_iff C l i _).mpr hz, fun h => hξ'.2 ?_⟩
    show ξ ∈ S.term (l + 1) i
    rw [hS]
    exact ⟨z, (lof_mem_totalTerm_iff C (l + 1) i _).mp h, hzξ⟩
  · rintro k ⟨z, hzξ, hz⟩
    refine (HasGrading.mem_iff (totalTerm_antitone S) hξ).mp
      ((lof_mem_totalTerm_iff S k i ξ).mpr ?_)
    rw [hS]
    exact ⟨z, (lof_mem_totalTerm_iff C k i _).mp hz.1, hzξ⟩

omit [DecidableEq ι] in
/-- The map induced on homology by a filtered chain map of degree `n` is a filtered map of
degree `n` for the induced filtrations. -/
theorem map_homologyMap_term_le (C : FiniteLengthFiltration K) (C' : FiniteLengthFiltration K')
    (f : K ⟶ K') (n : ℤ) (hf : ∀ k i, (C.term k i).map (f.f i).hom ≤ C'.term (k + n) i)
    (k : ℤ) (i : ι) :
    (homologyTerm C k i).map (HomologicalComplex.homologyMap f i).hom ≤
      homologyTerm C' (k + n) i := by
  rintro _ ⟨ξ, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨(HomologicalComplex.cyclesMap f i).hom z, ?_, ?_⟩
  · show (K'.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom z) ∈ C'.term (k + n) i
    have e : (K'.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom z) =
        (f.f i).hom ((K.iCycles i).hom z) :=
      congrArg (fun φ => φ.hom z) (HomologicalComplex.cyclesMap_i f i)
    rw [e]
    exact hf k i (Submodule.mem_map_of_mem hz)
  · exact (congrArg (fun φ => φ.hom z) (HomologicalComplex.homologyπ_naturality f i)).symm

end Maps

/-! ### The model `kinkComplex` -/

section Kink

/-- The homological degree of the six generators of the Lee complex of a diagram of the unknot
with one positive crossing: `0` for the four generators of the `0`-smoothing (two circles), `1`
for the two of the `1`-smoothing (one circle). -/
def kinkHeight : (Bool × Bool) ⊕ Bool → ℤ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The chains of homological degree `i`. -/
noncomputable def kinkGroup (i : ℤ) : Submodule ℚ ((Bool × Bool) ⊕ Bool →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {g | kinkHeight g = i}

/-- Lee's differential `FilteredModule.kink` of that diagram raises the homological degree by
one. -/
theorem kink_mem_kinkGroup (i : ℤ) : ∀ x ∈ kinkGroup i, FilteredModule.kink x ∈ kinkGroup (i + 1) := by
  intro x hx
  rw [kinkGroup, Finsupp.mem_supported'] at hx ⊢
  intro g hg
  rw [FilteredModule.kink_apply]
  rcases g with ⟨a, b⟩ | e
  · simp
  · have hi : i ≠ 0 := by rintro rfl; exact hg (by simp [kinkHeight])
    have h : ∀ a b, x (Sum.inl (a, b)) = 0 := fun a b =>
      hx _ (by simpa [kinkHeight] using hi.symm)
    simp [h]

/-- The Lee complex of the one-crossing diagram of the unknot, as a cochain complex. -/
noncomputable def kinkComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  ofGrading kinkGroup FilteredModule.kink kink_mem_kinkGroup FilteredModule.kink_comp_kink

/-- The chains of `q`-grading at least `k`, where `q = p + gr + n₊ - n₋` is
`FilteredModule.kinkDegree`. -/
noncomputable def kinkLevel (k : ℤ) : Submodule ℚ ((Bool × Bool) ⊕ Bool →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {g | k ≤ FilteredModule.kinkDegree g}

/-- The `q`-filtration of `kinkComplex`: the gradings of the generators are `-1`, `1` and `3`,
so it runs from the whole complex at `-1` to zero at `4`. -/
noncomputable def kinkFiltration : FiniteLengthFiltration kinkComplex where
  lower := -1
  upper := 4
  lower_le_upper := by norm_num
  term k i := (kinkLevel k).submoduleOf (kinkGroup i)
  antitone _ _ h _ := Submodule.comap_mono (FilteredModule.supported_degree_antitone _ h)
  map_le k := map_ofGrading_submoduleOf_le kinkGroup FilteredModule.kink kink_mem_kinkGroup
    FilteredModule.kink_comp_kink (kinkLevel k) fun v hv => by
      have hv' := (FilteredModule.mem_supported_degree_iff FilteredModule.kinkDegree k v).mp hv
      refine (FilteredModule.mem_supported_degree_iff FilteredModule.kinkDegree k _).mpr
        fun g hg => ?_
      rw [FilteredModule.kink_apply]
      rcases g with ⟨a, b⟩ | e
      · simp
      · cases e
        · have h1 := hv' (Sum.inl (true, false))
            (by simp [FilteredModule.kinkDegree] at hg ⊢; omega)
          have h2 := hv' (Sum.inl (false, true))
            (by simp [FilteredModule.kinkDegree] at hg ⊢; omega)
          simp [h1, h2]
        · have h1 := hv' (Sum.inl (true, true))
            (by simp [FilteredModule.kinkDegree] at hg ⊢; omega)
          have h2 := hv' (Sum.inl (false, false))
            (by simp [FilteredModule.kinkDegree] at hg ⊢; omega)
          simp [h1, h2]
  term_lower := funext fun i => eq_top_iff.mpr fun v _ =>
    (FilteredModule.mem_supported_degree_iff FilteredModule.kinkDegree (-1) _).mpr fun g hg => by
      exfalso
      rcases g with ⟨a, b⟩ | e
      · cases a <;> cases b <;> simp [FilteredModule.kinkDegree] at hg
      · cases e <;> simp [FilteredModule.kinkDegree] at hg
  term_upper := funext fun i => eq_bot_iff.mpr fun v hv => by
    refine (Submodule.mem_bot ℚ).mpr (Subtype.ext (Finsupp.ext fun g => ?_))
    refine (FilteredModule.mem_supported_degree_iff FilteredModule.kinkDegree 4 _).mp hv g ?_
    rcases g with ⟨a, b⟩ | e
    · cases a <;> cases b <;> simp [FilteredModule.kinkDegree]
    · cases e <;> simp [FilteredModule.kinkDegree]

/-- A generator as a chain of its degree. -/
noncomputable def kinkGenerator (g : (Bool × Bool) ⊕ Bool) : kinkComplex.X (kinkHeight g) :=
  (⟨Finsupp.single g 1, Finsupp.single_mem_supported ℚ 1 rfl⟩ : kinkGroup (kinkHeight g))

/-- Value. Each generator has its `q`-grading: `3` for `v₊ ⊗ v₊` and for the `v₊` of the
`1`-smoothing, `1` for `v₊ ⊗ v₋`, `v₋ ⊗ v₊` and that `v₋`, and `-1` for `v₋ ⊗ v₋`. -/
theorem hasGrading_kink_generator (g : (Bool × Bool) ⊕ Bool) :
    kinkFiltration.HasGrading
      (DirectSum.lof ℚ ℤ (fun i => kinkComplex.X i) (kinkHeight g) (kinkGenerator g))
      (FilteredModule.kinkDegree g) :=
  (hasGrading_lof_iff kinkFiltration _ _ _).mpr
    ⟨(FilteredModule.single_mem_supported_degree_iff FilteredModule.kinkDegree _ g).mpr le_rfl,
      fun h => absurd
        ((FilteredModule.single_mem_supported_degree_iff FilteredModule.kinkDegree _ g).mp h)
        (by omega)⟩

/-- Value. The sum of `v₋ ⊗ v₋`, of degree `0`, and of the generator `v₊` of degree `1` has the
grading `-1`, the smaller of their gradings. -/
theorem hasGrading_kink_mixed :
    kinkFiltration.HasGrading
      (DirectSum.lof ℚ ℤ (fun i => kinkComplex.X i) (kinkHeight (Sum.inl (false, false)))
          (kinkGenerator (Sum.inl (false, false))) +
        DirectSum.lof ℚ ℤ (fun i => kinkComplex.X i) (kinkHeight (Sum.inr true))
          (kinkGenerator (Sum.inr true))) (-1) :=
  hasGrading_add_of_lt kinkFiltration _ _ _ 3
    (by simpa [FilteredModule.kinkDegree] using
      hasGrading_kink_generator (Sum.inl (false, false)))
    (by simpa [FilteredModule.kinkDegree] using hasGrading_kink_generator (Sum.inr true))
    (by norm_num)

/-- Value. Lee's differential can raise the grading: it carries `v₋ ⊗ v₋`, of grading `-1`, to
the generator `v₊` of the `1`-smoothing, of grading `3`. -/
theorem kinkComplex_d_minus_minus :
    (kinkComplex.d 0 1).hom (kinkGenerator (Sum.inl (false, false))) =
      kinkGenerator (Sum.inr true) := by
  refine (ofGrading_d_succ_eq kinkGroup FilteredModule.kink kink_mem_kinkGroup
    FilteredModule.kink_comp_kink 0 _).trans (Subtype.ext ?_)
  show FilteredModule.kink (Finsupp.single (Sum.inl (false, false)) 1) =
    Finsupp.single (Sum.inr true) 1
  rw [FilteredModule.kink_apply]
  simp

/-- Non-example. The chains of `q`-grading at most `-k` decrease with `k` and are no finite
length filtration of `kinkComplex`: they are not subcomplexes. -/
theorem not_exists_term_eq_reversed :
    ¬ ∃ C : FiniteLengthFiltration kinkComplex, ∀ k i, C.term k i =
      (Finsupp.supported ℚ ℚ {g | FilteredModule.kinkDegree g ≤ -k}).submoduleOf (kinkGroup i) := by
  rintro ⟨C, hC⟩
  have h : kinkGenerator (Sum.inl (false, false)) ∈ C.term 1 0 := by
    erw [hC]
    exact Finsupp.single_mem_supported ℚ 1 (by simp [FilteredModule.kinkDegree])
  have h' := map_mem_term C 1 0 1 _ h
  rw [kinkComplex_d_minus_minus] at h'
  erw [hC] at h'
  have := (Finsupp.mem_supported' ℚ _).mp h' (Sum.inr true) (by simp [FilteredModule.kinkDegree])
  simp [kinkGenerator] at this

/-- Value. Lee's differential of the one-crossing diagram is a filtered map of degree `0` and
not one of degree `1`: it carries `v₊ ⊗ v₊`, of grading `3`, to the generator `v₊` of the
`1`-smoothing, of the same grading. -/
theorem not_map_kink_le_succ :
    ¬ ∀ k i j, (kinkFiltration.term k i).map (kinkComplex.d i j).hom ≤
      kinkFiltration.term (k + 1) j := by
  intro h
  have h3 : kinkGenerator (Sum.inl (true, true)) ∈ kinkFiltration.term 3 0 :=
    (FilteredModule.single_mem_supported_degree_iff FilteredModule.kinkDegree 3 _).mpr
      (by simp [FilteredModule.kinkDegree])
  have h4 := h 3 0 (0 + 1) (Submodule.mem_map_of_mem h3)
  rw [show (kinkComplex.d 0 (0 + 1)).hom (kinkGenerator (Sum.inl (true, true))) = _ from
    ofGrading_d_succ_eq kinkGroup FilteredModule.kink kink_mem_kinkGroup
      FilteredModule.kink_comp_kink 0 _] at h4
  have h5 := (FilteredModule.mem_supported_degree_iff FilteredModule.kinkDegree (3 + 1) _).mp h4
    (Sum.inr true) (by simp [FilteredModule.kinkDegree])
  change FilteredModule.kink (Finsupp.single (Sum.inl (true, true)) 1) (Sum.inr true) = 0 at h5
  rw [FilteredModule.kink_apply] at h5
  simp at h5

/-- Nothing has degree `-1`, so nothing is a boundary in degree `0`. -/
theorem kinkComplex_d_to_zero : kinkComplex.d ((ComplexShape.up ℤ).prev 0) 0 = 0 := by
  rw [CochainComplex.prev ℤ 0]
  ext x
  have hx : x = 0 := by
    refine Subtype.ext (Finsupp.ext fun g => (Finsupp.mem_supported' ℚ _).mp x.2 g ?_)
    rcases g with ⟨a, b⟩ | e <;> simp [kinkHeight]
  subst hx
  simp

/-- Value. In the homology of the Lee complex of the one-crossing diagram, with the filtration
induced by the `q`-filtration, the classes of the cycles `v₊ ⊗ v₊ - v₋ ⊗ v₋` and
`v₊ ⊗ v₋ - v₋ ⊗ v₊` have the gradings `-1` and `1`, the gradings of the two classes of the
unknot, and both cycles exist. -/
theorem hasGrading_kink_classes (S : FiniteLengthFiltration (homologyComplex kinkComplex))
    (hS : ∀ k i, S.term k i = homologyTerm kinkFiltration k i) :
    ∃ z w : kinkComplex.cycles 0,
      Subtype.val (p := (· ∈ kinkGroup 0)) ((kinkComplex.iCycles 0).hom z) =
          Finsupp.single (Sum.inl (true, true)) 1 - Finsupp.single (Sum.inl (false, false)) 1 ∧
        Subtype.val (p := (· ∈ kinkGroup 0)) ((kinkComplex.iCycles 0).hom w) =
          Finsupp.single (Sum.inl (true, false)) 1 - Finsupp.single (Sum.inl (false, true)) 1 ∧
        S.HasGrading (DirectSum.lof ℚ ℤ (fun i => (homologyComplex kinkComplex).X i) 0
          ((kinkComplex.homologyπ 0).hom z)) (-1) ∧
        S.HasGrading (DirectSum.lof ℚ ℤ (fun i => (homologyComplex kinkComplex).X i) 0
          ((kinkComplex.homologyπ 0).hom w)) 1 := by
  have : IsIso (kinkComplex.homologyπ 0) :=
    kinkComplex.isIso_homologyπ _ 0 rfl kinkComplex_d_to_zero
  have hinj := (ModuleCat.mono_iff_injective (kinkComplex.homologyπ 0)).1 inferInstance
  have key : ∀ (v : (Bool × Bool) ⊕ Bool →₀ ℚ) (hv : v ∈ kinkGroup 0),
      FilteredModule.kink v = 0 → ∀ n : ℤ, v ∈ kinkLevel n → v ∉ kinkLevel (n + 1) →
      ∃ z : kinkComplex.cycles 0,
        Subtype.val (p := (· ∈ kinkGroup 0)) ((kinkComplex.iCycles 0).hom z) = v ∧
          S.HasGrading (DirectSum.lof ℚ ℤ (fun i => (homologyComplex kinkComplex).X i) 0
            ((kinkComplex.homologyπ 0).hom z)) n := by
    intro v hv h0 n hn hn'
    let z := kinkComplex.cyclesMk (i := 0) (⟨v, hv⟩ : kinkGroup 0) (0 + 1)
      (CochainComplex.next ℤ 0)
      ((ofGrading_d_succ_eq kinkGroup FilteredModule.kink kink_mem_kinkGroup
        FilteredModule.kink_comp_kink 0 ⟨v, hv⟩).trans (Subtype.ext h0))
    have hz : (kinkComplex.iCycles 0).hom z = (⟨v, hv⟩ : kinkGroup 0) :=
      kinkComplex.i_cyclesMk (⟨v, hv⟩ : kinkGroup 0) (0 + 1) (CochainComplex.next ℤ 0) _
    refine ⟨z, congrArg Subtype.val hz, (hasGrading_lof_iff S 0 _ n).mpr ⟨?_, fun h => ?_⟩⟩
    · show (kinkComplex.homologyπ 0).hom z ∈ S.term n 0
      rw [hS]
      refine ⟨z, ?_, rfl⟩
      show (kinkComplex.iCycles 0).hom z ∈ kinkFiltration.term n 0
      rw [hz]
      exact hn
    · change (kinkComplex.homologyπ 0).hom z ∈ S.term (n + 1) 0 at h
      rw [hS] at h
      obtain ⟨z', hz', e⟩ := h
      obtain rfl := hinj e
      change (kinkComplex.iCycles 0).hom z ∈ kinkFiltration.term (n + 1) 0 at hz'
      rw [hz] at hz'
      exact hn' hz'
  have hgrp : ∀ a b a' b', Finsupp.single (Sum.inl (a, b) : (Bool × Bool) ⊕ Bool) (1 : ℚ) -
      Finsupp.single (Sum.inl (a', b')) 1 ∈ kinkGroup 0 := fun a b a' b' =>
    Submodule.sub_mem _ (Finsupp.single_mem_supported ℚ 1 rfl)
      (Finsupp.single_mem_supported ℚ 1 rfl)
  obtain ⟨z, hz, hz'⟩ := key _ (hgrp true true false false) FilteredModule.kink_low (-1)
    (Submodule.sub_mem _ (Finsupp.single_mem_supported ℚ 1 (by simp [FilteredModule.kinkDegree]))
      (Finsupp.single_mem_supported ℚ 1 (by simp [FilteredModule.kinkDegree])))
    fun h => by
      have := (Finsupp.mem_supported' ℚ _).mp h (Sum.inl (false, false))
        (by simp [FilteredModule.kinkDegree])
      simp at this
  obtain ⟨w, hw, hw'⟩ := key _ (hgrp true false false true) FilteredModule.kink_high 1
    (Submodule.sub_mem _ (Finsupp.single_mem_supported ℚ 1 (by simp [FilteredModule.kinkDegree]))
      (Finsupp.single_mem_supported ℚ 1 (by simp [FilteredModule.kinkDegree])))
    fun h => by
      have := (Finsupp.mem_supported' ℚ _).mp h (Sum.inl (true, false))
        (by simp [FilteredModule.kinkDegree])
      simp at this
  exact ⟨z, w, hz, hw, hz', hw'⟩

end Kink

/-! ### Lee's complex and Lee homology -/

section Lee

open KhovanovB KhovanovB.RasmussenSanity Diagram LinkPoly.HomflyExample

variable (D : PD) (o : D.Orientation)

/-- The chains of Lee's complex of homological degree `i`: those supported on the enhanced
states with `|v| - n₋ = i`. -/
noncomputable def leeGroup (i : ℤ) : Submodule ℚ (EnhancedState D → ℚ) :=
  ModuleComplex.supportedOn ℚ (fun x : EnhancedState D =>
    x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) i

/-- Lee's differential raises the homological degree by one. -/
theorem leeDifferential_mem_leeGroup (i : ℤ) :
    ∀ v ∈ leeGroup D o i, leeDifferential D v ∈ leeGroup D o (i + 1) := by
  intro v hv y hy
  have h1 : heightPart D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) v = v :=
    heightPart_eq_self fun x hx => by
      by_contra h
      exact hx (hv x fun h' => h (by dsimp only at h'; omega))
  rw [← h1, leeDifferential_heightPart, heightPart_apply, if_neg]
  intro h
  exact hy (by dsimp only; omega)

/-- Lee's complex `CKh′(D)` as a cochain complex. -/
noncomputable def leeComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  ofGrading (leeGroup D o) (leeDifferential D) (leeDifferential_mem_leeGroup D o)
    (KhovanovB.LeeSanity.leeDifferential_comp_self_diagram D)

/-- Lee's complex of a diagram, with the filtration by the `q`-grading, is a complex with a
finite length filtration. -/
theorem exists_term_eq_qFiltration :
    ∃ C : FiniteLengthFiltration (leeComplex D o),
      ∀ k i, C.term k i = (qFiltration D o k).submoduleOf (leeGroup D o i) := by
  obtain ⟨a, b, ha, hb⟩ := qFiltration_finite_length D o
  refine ⟨⟨a, max a b, le_max_left a b, fun k i => (qFiltration D o k).submoduleOf (leeGroup D o i),
    fun k l h i => Submodule.comap_mono (qFiltration_antitone D o h),
    fun k => map_ofGrading_submoduleOf_le _ _ (leeDifferential_mem_leeGroup D o) _
      (qFiltration D o k) fun f hf => leeDifferential_mem_qFiltration o D.isPlanar k f hf,
    funext fun i => ?_, funext fun i => ?_⟩, fun _ _ => rfl⟩
  · show (qFiltration D o a).submoduleOf (leeGroup D o i) = ⊤
    rw [ha]
    exact Submodule.comap_top _
  · show (qFiltration D o (max a b)).submoduleOf (leeGroup D o i) = ⊥
    have h : qFiltration D o (max a b) = ⊥ :=
      le_bot_iff.mp (hb ▸ qFiltration_antitone D o (le_max_right a b))
    rw [h]
    exact (Submodule.comap_bot _).trans (Submodule.ker_subtype _)

/-- The generator of an enhanced state, as a chain of its degree. -/
theorem basisFun_mem_leeGroup (x : EnhancedState D) : Pi.basisFun ℚ (EnhancedState D) x ∈
    leeGroup D o (x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  intro y hy
  have : y ≠ x := fun h => hy (by rw [h])
  simp [this]

/-- Value. For that filtration of Lee's complex the grading of a generator is its `q`-grading
`p + gr + n₊ - n₋`, the degree `qDegree` of the generator plus `n₊ - 2 n₋`. -/
theorem hasGrading_generator (C : FiniteLengthFiltration (leeComplex D o))
    (hC : ∀ k i, C.term k i = (qFiltration D o k).submoduleOf (leeGroup D o i))
    (x : EnhancedState D) :
    C.HasGrading (DirectSum.lof ℚ ℤ (fun i => (leeComplex D o).X i)
        (x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
        (⟨_, basisFun_mem_leeGroup D o x⟩ : leeGroup D o _))
      (x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  refine (hasGrading_lof_iff C _ _ _).mpr ?_
  rw [show (fun l => C.term l (x.height -
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) = _ from funext fun l => hC l _]
  exact hasGrading_basis_qFiltration D o x

/-- Lee homology `Kh′(D)` in all homological degrees, as a complex with zero differential. -/
noncomputable def leeHomologyComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  ofGrading (leeHomologyDegree D o) 0 (fun _ x _ => by simp) (LinearMap.zero_comp _)

/-- Lee homology with the filtration induced by the `q`-filtration of Lee's complex is a
complex with a finite length filtration. -/
theorem exists_term_eq_leeFiltration :
    ∃ C : FiniteLengthFiltration (leeHomologyComplex D o),
      ∀ k i, C.term k i = (leeFiltration D o k).submoduleOf (leeHomologyDegree D o i) := by
  obtain ⟨a, b, ha, hb⟩ := leeFiltration_finite_length D o
  refine ⟨⟨a, max a b, le_max_left a b,
    fun k i => (leeFiltration D o k).submoduleOf (leeHomologyDegree D o i),
    fun k l h i => Submodule.comap_mono (leeFiltration_antitone D o h),
    fun k => map_ofGrading_submoduleOf_le _ _ _ _ (leeFiltration D o k) fun x _ => by simp,
    funext fun i => ?_, funext fun i => ?_⟩, fun _ _ => rfl⟩
  · show (leeFiltration D o a).submoduleOf (leeHomologyDegree D o i) = ⊤
    rw [ha]
    exact Submodule.comap_top _
  · show (leeFiltration D o (max a b)).submoduleOf (leeHomologyDegree D o i) = ⊥
    have h : leeFiltration D o (max a b) = ⊥ :=
      le_bot_iff.mp (hb ▸ leeFiltration_antitone D o (le_max_right a b))
    rw [h]
    exact (Submodule.comap_bot _).trans (Submodule.ker_subtype _)

/-- For that filtration the grading of a class of one homological degree is the grading `s` of
the induced filtration of Lee homology. -/
theorem hasGrading_class_iff (C : FiniteLengthFiltration (leeHomologyComplex D o))
    (hC : ∀ k i, C.term k i = (leeFiltration D o k).submoduleOf (leeHomologyDegree D o i))
    (i : ℤ) (ξ : leeHomologyDegree D o i) (k : ℤ) :
    C.HasGrading (DirectSum.lof ℚ ℤ (fun i => (leeHomologyComplex D o).X i) i ξ) k ↔
      FilteredComplex.HasGrading (leeFiltration D o) (ξ : LeeHomology D) k := by
  refine (hasGrading_lof_iff C _ _ _).trans ?_
  rw [show (fun l => C.term l i) = _ from funext fun l => hC l i]
  exact Iff.rfl

/-- Value. In the Lee homology of the circle without crossings, the standard diagram of the
unknot, the classes of the two generators have degree `0` and gradings `1` and `-1`. -/
theorem hasGrading_unknot_classes
    (C : FiniteLengthFiltration (leeHomologyComplex (loops 1) (loopsO 1)))
    (hC : ∀ k i, C.term k i =
      (leeFiltration (loops 1) (loopsO 1) k).submoduleOf (leeHomologyDegree (loops 1) (loopsO 1) i)) :
    ∃ h : ∀ a, circleClass a ∈ leeHomologyDegree (loops 1) (loopsO 1) 0,
      C.HasGrading (DirectSum.lof ℚ ℤ (fun i => (leeHomologyComplex (loops 1) (loopsO 1)).X i) 0
          (⟨_, h false⟩ : leeHomologyDegree (loops 1) (loopsO 1) 0)) 1 ∧
        C.HasGrading (DirectSum.lof ℚ ℤ (fun i => (leeHomologyComplex (loops 1) (loopsO 1)).X i) 0
          (⟨_, h true⟩ : leeHomologyDegree (loops 1) (loopsO 1) 0)) (-1) := by
  refine ⟨fun a => (mem_leeHomologyDegree_iff _ 0 _).mpr ⟨_, fun y _ => ?_, rfl⟩, ?_, ?_⟩
  · have h1 : y.height = 0 := height_of_numCrossings_eq_zero rfl y
    have h2 : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = -1).card = 0 := by
      decide
    rw [h1, h2]
    rfl
  · exact (hasGrading_class_iff _ _ C hC 0 _ 1).mpr hasGrading_circleClass_plus
  · exact (hasGrading_class_iff _ _ C hC 0 _ (-1)).mpr hasGrading_circleClass_minus

/-- Value. For a diagram of a knot with `n` crossings, all positive, whose all-zero smoothing,
the oriented resolution, has `k` circles: colour these circles so that the two arcs at every
crossing lie on circles of different colours.  The canonical cycle of the colouring, the tensor
product of `v₊ + v₋` on the circles coloured `false` and of `v₊ - v₋` on those coloured `true`,
has a class of degree `0` and of grading `n - k` in Lee homology. -/
theorem hasGrading_canonical_of_positive (h1 : D.numComponentsB = 1)
    (hpos : ∀ c, D.sign o c = 1) (C : FiniteLengthFiltration (leeHomologyComplex D o))
    (hC : ∀ k i, C.term k i = (leeFiltration D o k).submoduleOf (leeHomologyDegree D o i)) :
    ∃ (κ : D.Circle (fun _ => false) → Bool) (z : LinearMap.ker (leeDifferential D))
      (h0 : (Submodule.Quotient.mk z : LeeHomology D) ∈ leeHomologyDegree D o 0),
      (∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
        κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) ∧
      (z : EnhancedState D → ℚ) = ∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ K, if κ K && ε K then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩ ∧
      C.HasGrading (DirectSum.lof ℚ ℤ (fun i => (leeHomologyComplex D o).X i) 0
          (⟨_, h0⟩ : leeHomologyDegree D o 0))
        ((D.numCrossings : ℤ) - D.numCircles (fun _ => false)) := by
  obtain ⟨κ, z, -, hκ, hz, -, hg, -⟩ :=
    exists_canonical_sMin_of_positive o D.isPlanar h1 hpos
  have hs := (sMin_sMax_of_alternating_corner o D.isPlanar h1 κ hκ).1
  have hp : (Finset.univ.filter fun c => D.sign o c = 1).card = D.numCrossings := by
    rw [Finset.filter_true_of_mem fun c _ => hpos c]
    simp
  have hn : (Finset.univ.filter fun c => D.sign o c = -1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ h
    rw [hpos c] at h
    norm_num at h
  refine ⟨κ, z, (mem_leeHomologyDegree_iff o 0 _).mpr ⟨z, fun y hy => ?_, rfl⟩, hκ, hz, ?_⟩
  · rw [hn]
    by_contra hh
    refine hy ?_
    rw [hz, Finset.sum_apply]
    refine Finset.sum_eq_zero fun ε _ => ?_
    have hne : y ≠ ⟨fun _ => false, ε⟩ := fun h => hh (by simp [h, EnhancedState.height])
    simp [hne]
  · rw [hp, hn] at hs
    refine (hasGrading_class_iff D o C hC 0 _ _).mpr ?_
    have : (D.numCrossings : ℤ) - D.numCircles (fun _ => false) = sMin D o := by
      rw [hs]
      push_cast
      ring
    rw [this]
    exact hg

end Lee

end FilteredComplex.FiniteLengthFiltration.Sanity
