import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.Independence
import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.Surjectivity

/-!
# The ideal of a group presentation: generators and quotient

Over a field of characteristic zero, the ideal of a group presentation among the invariant matrices
is the smallest two-sided ideal which contains `det A_i - 1` for the generators and `w(A) - 1` for
the relators and, with each matrix, the scalar matrix of its trace. The quotient by this ideal is
the ring of the invariant matrices over the universal representation ring of the group.
-/

open Matrix MvPolynomial Skein Published3.CharacterVariety

namespace ComplementaryLemmas.PresentationIdeal

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {I : Type*}
  {rels : Set (FreeGroup I)}

variable (rels) in
/-- **Generators of the ideal of a group presentation.** Over a field of characteristic zero it is
the smallest two-sided ideal of invariant matrices which contains `det A_i - 1` for every generator
`i` and `w(A) - 1` for every relator `w`, and which contains with each matrix the scalar matrix of
its trace. -/
theorem isLeast_presentationIdeal : IsLeast {J : TwoSidedIdeal (invariantMatrices K n I) |
    (∀ (i : I) x, x.1 = ((generatorMatrix K n i).det - 1) • (1 : Matrix (Fin n) (Fin n) _) →
        x ∈ J) ∧
      (∀ w x, FreeGroup.mk w ∈ rels → x.1 = wordMatrix K n w - 1 → x ∈ J) ∧
      ∀ x ∈ J, ∀ y, y.1 = x.1.trace • (1 : Matrix (Fin n) (Fin n) _) → y ∈ J}
    (presentationIdeal K n I rels) := by
  refine ⟨⟨fun i x hx ↦ ?_, fun w x hw hx ↦ ?_, fun x hx y hy ↦ ?_⟩, fun J hJ x hx ↦ ?_⟩
  · refine mem_presentationIdeal_iff.2 fun a b ↦ ?_
    rw [hx]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  · refine mem_presentationIdeal_iff.2 fun a b ↦ ?_
    rw [hx]
    exact Ideal.subset_span (Or.inr ⟨w, hw, a, b, rfl⟩)
  · refine mem_presentationIdeal_iff.2 fun a b ↦ ?_
    rw [hy]
    exact Ideal.mul_mem_right _ _ (sum_mem fun c _ ↦ mem_presentationIdeal_iff.1 hx c c)
  · let J' : AddSubgroup (Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) K)) :=
      { carrier := {M | ∃ y ∈ J, y.1 = M}
        add_mem' := by
          rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
          exact ⟨y + z, J.add_mem hy hz, rfl⟩
        zero_mem' := ⟨0, J.zero_mem, rfl⟩
        neg_mem' := by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨-y, J.neg_mem hy, rfl⟩ }
    have hJ' : ∀ N (hN : ∀ g, polyMatrixConjAction K n I g N = N),
        (⟨N, hN⟩ : invariantMatrices K n I) ∈ J → N ∈ J' := fun N hN h ↦ ⟨_, h, rfl⟩
    have hx' : x.1 ∈ J' := by
      refine mem_of_entries_mem x.2 (mem_presentationIdeal_iff.1 hx) ?_ ?_ ?_ (fun i ↦ ?_)
        fun w hw ↦ ?_
      · rintro N hN _ ⟨y, hy, rfl⟩
        exact ⟨_, J.mul_mem_left ⟨N, hN⟩ _ hy, rfl⟩
      · rintro N hN _ ⟨y, hy, rfl⟩
        exact ⟨_, J.mul_mem_right _ ⟨N, hN⟩ hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hJ' _ (fun g ↦ polyMatrixConjAction_smul_one (polyConjAction_trace (y.2 g)))
          (hJ.2.2 y hy _ rfl)
      · exact hJ' _ (fun g ↦ polyMatrixConjAction_smul_one (by
          rw [map_sub, map_one, polyConjAction_det (generatorMatrix_invariant i g)])) (hJ.1 i _ rfl)
      · exact hJ' _ (fun g ↦ polyMatrixConjAction_sub (polyMatrixConjAction_wordMatrix g w)
          (polyMatrixConjAction_wordMatrix g [])) (hJ.2.1 w _ hw rfl)
    obtain ⟨y, hy, hyx⟩ := hx'
    exact Subtype.ext hyx ▸ hy

variable (rels) in
/-- **The quotient by the ideal of a group presentation.** Over a field of characteristic zero it is
the ring of the invariant matrices over the universal representation ring of the group, by
evaluation at the universal representation. -/
theorem exists_quotient_hom : ∃ φ : (presentationIdeal K n I rels).ringCon.Quotient →+*
    Matrix (Fin n) (Fin n) (SLRepRing K n (PresentedGroup rels)),
    Function.Injective φ ∧ Set.range φ = {M | ∀ g, matrixConjAction K n _ g M = M} ∧
      ∀ w x, x.1 = wordMatrix K n w → φ (RingCon.mk' _ x) =
        (universalRep K n _ (PresentedGroup.mk rels (FreeGroup.mk w))).1 := by
  let f : invariantMatrices K n I →+*
      Matrix (Fin n) (Fin n) (SLRepRing K n (PresentedGroup rels)) :=
    (evalUniversal K n PresentedGroup.of).mapMatrix.toRingHom.comp (invariantMatrices K n I).subtype
  have hf : ∀ x, f x = 0 ↔ x ∈ presentationIdeal K n I rels := fun x ↦ by
    rw [mem_presentationIdeal_iff]
    simp only [← evalUniversal_eq_zero_iff, ← Matrix.ext_iff]
    rfl
  have hker : ∀ x y, (presentationIdeal K n I rels).ringCon x y ↔ f x = f y := fun x y ↦ by
    rw [TwoSidedIdeal.rel_iff, ← hf, map_sub, sub_eq_zero]
  refine ⟨(presentationIdeal K n I rels).ringCon.lift f fun {x y} h ↦ (hker x y).1 h, ?_, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hker x y).2 h)
  · ext M
    constructor
    · rintro ⟨⟨x⟩, rfl⟩ g
      exact matrixConjAction_map_evalUniversal (x.2 g)
    · intro hM
      obtain ⟨N, hN, rfl⟩ := exists_map_evalUniversal_eq (PresentedGroup.closure_range_of rels) hM
      exact ⟨RingCon.mk' _ ⟨N, hN⟩, rfl⟩
  · intro w x hx
    have h1 : FreeGroup.lift (fun i ↦ universalRep K n _ (PresentedGroup.of (rels := rels) i)) =
        (universalRep K n _).comp (PresentedGroup.mk rels) :=
      FreeGroup.ext_hom _ _ fun i ↦ FreeGroup.lift_apply_of
    change (evalUniversal K n PresentedGroup.of).mapMatrix x.1 = _
    rw [hx]
    exact (map_evalAt_wordMatrix _ w).trans (congrArg Subtype.val (DFunLike.congr_fun h1 _))

end ComplementaryLemmas.PresentationIdeal
