import Canon.Lemmas.Checks.AlgebraicSet.PureParts

/-!
# The decomposition of a plane algebraic set by dimension

Over an algebraically closed field, the algebraic subsets of the plane of pure dimension zero are
the finite sets, those of pure dimension one are the plane curves, and those of pure dimension two
are the empty set and the whole plane.  So an algebraic subset of the plane is in exactly one way
the disjoint union of a finite set, a plane curve and a set that is empty or the whole plane, and
the three sets are the parts `MvPolynomial.purePart` of dimension zero, one and two.
-/

namespace Checks.PurePart

open MvPolynomial PureParts

attribute [local instance] zariski

variable {K : Type*} [Field K]

/-- The part of dimension two of a plane set is empty or the whole plane. -/
theorem purePart_two_eq_empty_or_univ (V : Set (Fin 2 → K)) :
    purePart K 2 V = ∅ ∨ purePart K 2 V = Set.univ := by
  refine (purePart K 2 V).eq_empty_or_nonempty.imp_right fun ⟨x, hx⟩ => ?_
  obtain ⟨P, hP, hdim, -⟩ := mem_purePart.1 hx
  refine Set.eq_univ_of_forall fun y => mem_purePart.2 ⟨P, hP, hdim, ?_⟩
  simp [eq_bot_of_ringKrullDim_eq_two (P := P) (by exact_mod_cast hdim)]

/-- The part of dimension zero of a plane set is finite. -/
theorem finite_purePart_zero (V : Set (Fin 2 → K)) : (purePart K 0 V).Finite := by
  refine Set.Finite.biUnion ((Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (vanishingIdeal K V)).subset fun P hP => hP.1) fun P hP => ?_
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  have h1 := eq_vanishingIdeal_singleton_of_ringKrullDim_eq_zero hP.1.1.1
    (by exact_mod_cast hP.2) ha
  rw [h1, zeroLocus_vanishingIdeal_singleton] at hb
  exact hb.symm

variable [IsAlgClosed K]

/-- The algebraic sets of pure dimension zero of the plane are the finite sets. -/
theorem isPure_zero_iff {V : Set (Fin 2 → K)} : IsPure 0 V ↔ V.Finite := by
  refine ⟨fun h => isPure_iff.1 h ▸ finite_purePart_zero V, fun h => isPure_iff.2 ?_⟩
  have : T1Space (Fin 2 → K) := ⟨fun x =>
    isClosed_iff_zeroLocus_vanishingIdeal.2 (zeroLocus_vanishingIdeal_singleton x)⟩
  have hV := isClosed_iff_zeroLocus_vanishingIdeal.1 h.isClosed
  rw [zeroLocus_vanishingIdeal_eq_union_purePart, purePart_finite one_ne_zero h,
    purePart_finite two_ne_zero h, Set.union_empty, Set.union_empty] at hV
  exact hV

/-- The algebraic sets of pure dimension one of the plane are the plane curves. -/
theorem isPure_one_iff {V : Set (Fin 2 → K)} :
    IsPure 1 V ↔ ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ V = zeroLocus K (Ideal.span {f}) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨f, hf, e⟩ := exists_purePart_one_eq_zeroLocus_span_singleton V
    exact ⟨f, hf, (isPure_iff.1 h).symm.trans e⟩
  · rintro ⟨f, hf, rfl⟩
    exact isPure_iff.2 (purePart_one_zeroLocus_span_singleton hf)

/-- The algebraic sets of pure dimension two of the plane are the empty set and the plane. -/
theorem isPure_two_iff {V : Set (Fin 2 → K)} : IsPure 2 V ↔ V = ∅ ∨ V = Set.univ := by
  refine ⟨fun h => isPure_iff.1 h ▸ purePart_two_eq_empty_or_univ V, ?_⟩
  rintro (rfl | rfl)
  · exact isPure_iff.2 (purePart_empty 2)
  · exact isPure_iff.2 purePart_two_univ

/-- An algebraic set `V` of the plane is in exactly one way the disjoint union of a finite set, a
plane curve and a set that is empty or the whole plane, and the three sets are the parts of pure
dimension zero, one and two of `V`. -/
theorem disjoint_union_iff_eq_purePart {V : Set (Fin 2 → K)}
    (hV : zeroLocus K (vanishingIdeal K V) = V) (V₀ V₁ V₂ : Set (Fin 2 → K)) :
    (V₀.Finite ∧ (∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ V₁ = zeroLocus K (Ideal.span {f})) ∧
        (V₂ = ∅ ∨ V₂ = Set.univ) ∧ Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₁ V₂ ∧
        V = V₀ ∪ V₁ ∪ V₂) ↔
      V₀ = purePart K 0 V ∧ V₁ = purePart K 1 V ∧ V₂ = purePart K 2 V := by
  have h := isPure_and_disjoint_and_iUnion_eq_iff (isClosed_iff_zeroLocus_vanishingIdeal.2 hV)
    ![V₀, V₁, V₂]
  have hu : ⋃ i, ![V₀, V₁, V₂] i = V₀ ∪ V₁ ∪ V₂ := Set.ext fun x => by
    simp [Fin.exists_fin_succ, or_assoc]
  have hd : Pairwise (Function.onFun Disjoint ![V₀, V₁, V₂]) ↔
      Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₁ V₂ := by
    simp [Pairwise, Fin.forall_fin_succ, Function.onFun, disjoint_comm, and_assoc]
    tauto
  rw [hu, hd] at h
  simp only [Fin.forall_fin_succ, Fin.isValue] at h
  simpa [← isPure_zero_iff, ← isPure_one_iff, ← isPure_two_iff, and_assoc, eq_comm] using h

end Checks.PurePart
