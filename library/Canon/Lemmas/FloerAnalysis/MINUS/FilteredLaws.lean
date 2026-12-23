/-
When an endomorphism of a free module over `F₂[U_1, …, U_l]` makes a filtered complex.
-/
import Canon.Grid.Filtered
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.GradedModule.Internal

/-!
# The laws of the filtered complex

The free module over `F₂[U_1, …, U_l]` on finitely many generators with a Maslov grading `M` and
an Alexander grading `A` is a filtered complex for an endomorphism of square zero as soon as each
monomial `U^k y` in the image of a generator `x` has `M y - 2 |k| = M x - 1` and lies in the level
of `x`.

## Main results

* `FloerAnalysis.MinusLaws.mem_maslovPiece_iff`, `FloerAnalysis.MinusLaws.mem_alexanderLevel_iff`.
* `FloerAnalysis.MinusLaws.isFilteredComplex`.
-/

open HeegaardFloer

namespace FloerAnalysis.MinusLaws

variable {G : Type*} {l : ℕ} {ι : Type*} [DecidableEq ι]

/-- An element of the free module is the sum of its monomials. -/
theorem eq_sum_monomials (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    c = ∑ x ∈ c.support, ∑ m ∈ (c x).support,
      Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (c x)]
  rw [← Finsupp.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hone : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  rw [Finsupp.singleAddHom_apply, hone _ (MvPolynomial.mem_support_iff.1 hm)]

/-- The monomials of `U^m x`. -/
theorem mem_support_single_monomial {x x' : G} {m m' : Fin l →₀ ℕ}
    (h : m' ∈ ((Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) :
      G →₀ MvPolynomial (Fin l) (ZMod 2)) x').support) : x' = x ∧ m' = m := by
  classical
  by_cases hx : x = x'
  · subst hx
    rw [Finsupp.single_eq_same] at h
    exact ⟨rfl, Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h)⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hx)] at h
    simp at h

/-- The Maslov piece consists of the sums of monomials of its degree. -/
theorem mem_maslovPiece_iff {M : G → ℤ} {e : ℤ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} :
    c ∈ maslovPiece M e ↔ ∀ x, ∀ m ∈ (c x).support, M x - 2 * ∑ i, (m i : ℤ) = e := by
  classical
  refine ⟨fun h => AddSubgroup.closure_induction (p := fun c _ => ∀ x, ∀ m ∈ (c x).support,
    M x - 2 * ∑ i, (m i : ℤ) = e) ?_ (by simp) ?_ ?_ h, fun h => ?_⟩
  · rintro c ⟨x, m, hxm, rfl⟩ x' m' hm'
    obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
    exact hxm
  · intro c c' _ _ hc hc' x m hm
    rw [Finsupp.add_apply] at hm
    exact (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hc x m) (hc' x m)
  · intro c _ hc x m hm
    rw [Finsupp.neg_apply, MvPolynomial.support_neg] at hm
    exact hc x m hm
  · rw [eq_sum_monomials c]
    exact AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m hm =>
      AddSubgroup.subset_closure ⟨x, m, h x m hm, rfl⟩

/-- The Alexander level consists of the sums of monomials within it. -/
theorem mem_alexanderLevel_iff {comp : Fin l → ι} {A : G → ι → ℚ} {s : ι → ℚ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} :
    c ∈ alexanderLevel comp A s ↔ ∀ x, ∀ m ∈ (c x).support, ∀ j,
      A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j := by
  classical
  refine ⟨fun h => Submodule.span_induction (p := fun c _ => ∀ x, ∀ m ∈ (c x).support, ∀ j,
    A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j) ?_ (by simp) ?_ ?_ h,
    fun h => ?_⟩
  · rintro c ⟨x, m, hxm, rfl⟩ x' m' hm'
    obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
    exact hxm
  · intro c c' _ _ hc hc' x m hm
    rw [Finsupp.add_apply] at hm
    exact (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hc x m) (hc' x m)
  · intro p c _ hc x m hm j
    rw [Finsupp.smul_apply, smul_eq_mul] at hm
    obtain ⟨m₁, -, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p (c x) hm)
    have h0 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m₁ i : ℚ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    linarith [hc x m₂ hm₂ j]
  · rw [eq_sum_monomials c]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun m hm =>
      Submodule.subset_span ⟨x, m, h x m hm, rfl⟩

/-- A monomial of an image `f c` comes from a monomial of `c` and a monomial in the image of a
generator. -/
theorem exists_of_mem_support_map {G' : Type*}
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)))
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} {y : G'} {m : Fin l →₀ ℕ}
    (hm : m ∈ ((f c) y).support) :
    ∃ x, ∃ m₁ ∈ (c x).support, ∃ m₂ ∈ (f (Finsupp.single x 1) y).support, m = m₁ + m₂ := by
  classical
  rw [← Finsupp.sum_single c, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hx
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hx)
  exact ⟨x, m₁, h₁, m₂, h₂, rfl⟩

/-- **The laws of a filtered complex.**  An endomorphism of square zero whose monomials lower the
grading by one and stay in the level of their source makes the free module a filtered complex. -/
theorem isFilteredComplex [Fintype G] (M : G → ℤ) (comp : Fin l → ι) (A : G → ι → ℚ)
    (d : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hM : ∀ x y, ∀ m ∈ (d (Finsupp.single x 1) y).support,
      M y - 2 * ∑ i, (m i : ℤ) = M x - 1)
    (hA : ∀ x y, ∀ m ∈ (d (Finsupp.single x 1) y).support, ∀ j,
      A y j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ A x j)
    (hd : d ∘ₗ d = 0) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) d := by
  classical
  have hsum : ∀ i : Fin l, ∑ j, ((Finsupp.single i 1 : Fin l →₀ ℕ) j : ℤ) = 1 := fun i => by
    rw [Finset.sum_eq_single i] <;> simp +contextual [Finsupp.single_eq_of_ne]
  have hfilter : ∀ (i : Fin l) (j : ι), ∑ k ∈ Finset.univ.filter (fun k => comp k = j),
      ((Finsupp.single i 1 : Fin l →₀ ℕ) k : ℚ) = if comp i = j then 1 else 0 := fun i j => by
    rw [Finset.sum_filter, Finset.sum_eq_single i] <;> simp +contextual [Finsupp.single_eq_of_ne]
  refine ⟨fun i j => ?_, ?_, fun a e c hc => ?_, fun i e c hc => ?_, fun s t hst c hc => ?_,
    fun i s c hc => ?_, ⟨fun j => ∑ x, |A x j|, fun s hs => ?_⟩, fun s c hc => ?_,
    fun s c hc => ?_, fun e c hc => ?_, hd⟩
  · by_cases h : j = comp i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · rw [GradedModule.isInternal_addSubgroup_iff]
    refine ⟨fun e => disjoint_iff.2 (eq_bot_iff.2 fun c hc => ?_), eq_top_iff.2 fun c _ => ?_⟩
    · obtain ⟨hc, hc'⟩ := AddSubgroup.mem_inf.1 hc
      have key : ∀ x, ∀ m ∈ (c x).support, M x - 2 * ∑ i, (m i : ℤ) ≠ e := by
        refine AddSubgroup.iSup_induction (C := fun c => ∀ x, ∀ m ∈ (c x).support,
          M x - 2 * ∑ i, (m i : ℤ) ≠ e) _ hc' (fun e' c' h => ?_) (by simp) ?_
        · by_cases he : e' = e
          · simp only [he, ne_eq, not_true_eq_false, iSup_false, AddSubgroup.mem_bot] at h
            simp [h]
          · simp only [ne_eq, he, not_false_eq_true, iSup_pos] at h
            exact fun x m hm => (mem_maslovPiece_iff.1 h x m hm).symm ▸ he
        · intro c₁ c₂ h₁ h₂ x m hm
          rw [Finsupp.add_apply] at hm
          exact (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (h₁ x m) (h₂ x m)
      rw [AddSubgroup.mem_bot]
      ext x m
      by_contra hne
      have hm : m ∈ (c x).support := MvPolynomial.mem_support_iff.2 (by simpa using hne)
      exact key x m hm (mem_maslovPiece_iff.1 hc x m hm)
    · rw [eq_sum_monomials c]
      exact AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m _ =>
        AddSubgroup.mem_iSup_of_mem (M x - 2 * ∑ i, (m i : ℤ))
          (AddSubgroup.subset_closure ⟨x, m, rfl, rfl⟩)
  · rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp
    · simpa using hc
  · rw [mem_maslovPiece_iff] at hc ⊢
    intro x m hm
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
    simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib,
      hsum]
    linarith [hc x m' hm']
  · exact mem_alexanderLevel_iff.2 fun x m hm j =>
      (mem_alexanderLevel_iff.1 hc x m hm j).trans (hst j)
  · rw [mem_alexanderLevel_iff] at hc ⊢
    intro x m hm j
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
    simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Pi.sub_apply,
      Finset.sum_add_distrib, hfilter, Pi.single_apply, eq_comm (a := j)]
    split_ifs <;> linarith [hc x m' hm' j]
  · refine eq_top_iff.2 fun c _ => mem_alexanderLevel_iff.2 fun x m _ j => ?_
    have h1 : A x j ≤ ∑ x, |A x j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |A x j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    have h2 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    linarith [hs j]
  · rw [Submodule.mem_toAddSubgroup, mem_alexanderLevel_iff] at hc
    rw [eq_sum_monomials c]
    exact AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m hm =>
      AddSubgroup.mem_iSup_of_mem (M x - 2 * ∑ i, (m i : ℤ))
        ⟨Submodule.subset_span ⟨x, m, hc x m hm, rfl⟩,
          AddSubgroup.subset_closure ⟨x, m, rfl, rfl⟩⟩
  · rw [mem_alexanderLevel_iff] at hc ⊢
    intro y m hm j
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := exists_of_mem_support_map d hm
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    linarith [hA x y m₂ h₂ j, hc x m₁ h₁ j]
  · rw [mem_maslovPiece_iff] at hc ⊢
    intro y m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := exists_of_mem_support_map d hm
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    linarith [hM x y m₂ h₂, hc x m₁ h₁]

end FloerAnalysis.MinusLaws
