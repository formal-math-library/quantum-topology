/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowsValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FlipsUndone
import Canon.Lemmas.HQFT.StateSum.StateBases

/-!
# Representatives of finitely many degrees at a level of coupons

The representatives of a finite set of degrees closed under inverses, with the states below the
ranks, undo every flip whose tetrahedron has its degrees in the set.  Some such set has the
degrees of given tetrahedra and, as does every larger one, covers a given level of coupons inside
a rim.

## Main results

* `FieldTheoryResults.CouponRows.deg_eq_mul_of_mem_states`: states join labels of multiplying degrees.
* `FieldTheoryResults.CouponRows.isUndoneAt_model`: every flip is undone.
* `FieldTheoryResults.CouponRows.exists_degrees_model`: a set of degrees.
-/

open CategoryTheory MonoidalCategory StateSum TensorCat
open HQFT.StateSum (Reps)
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip)
open scoped Classical

universe w w' u v

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

/-- The states of representatives below the ranks join labels whose degrees multiply. -/
theorem deg_eq_mul_of_mem_states (a b c : R.FinLabel F) (i : Fin N)
    (hi : i ∈ Finset.univ.filter fun i : Fin N =>
      (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c)) :
    Graded.labelDeg F b = Graded.labelDeg F a * Graded.labelDeg F c := by
  by_contra hne
  rw [Finset.mem_filter, R.rank_eq_zero hne] at hi
  exact Nat.not_lt_zero _ hi.2

/-- The states of representatives not below the ranks vanish. -/
theorem B_eq_zero_of_notMem (a b c : R.FinLabel F) (i : Fin N)
    (hi : i ∉ Finset.univ.filter fun i : Fin N =>
      (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c)) :
    R.B (R.incl F a) (R.incl F b) (R.incl F c) i = 0 ∧
      R.B' (R.incl F a) (R.incl F b) (R.incl F c) i = 0 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  exact ⟨R.B_eq_zero _ _ _ _ hi, R.B'_eq_zero _ _ _ _ hi⟩

/-- **Representatives undo every flip** whose tetrahedron has its degrees among theirs. -/
theorem isUndoneAt_model (hγ : γ.IsGFusion k) (hinv : ∀ g ∈ F, g⁻¹ ∈ F)
    {T : Fin 4 → Fin 4 → G} (hT : ∀ a b c, T a c = T a b * T b c) (hTF : ∀ a b, T a b ∈ F)
    {V : Type*} {n : ℕ} (f : Flip V n) :
    HQFTRows.IsUndoneAt f (R.model hN).gp (R.model hN).gn
      (fun g => Finset.univ.filter fun l : R.FinLabel F => Graded.labelDeg F l = g)
      (fun a b c => Finset.univ.filter fun i : Fin N =>
        (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
      (fun j => scalarTraceForm k (Graded.label R.S F j) (𝟙 (Graded.label R.S F j))) T :=
  HQFTRows.isUndoneAt (Graded.isLabelFamily_label R.isRepresentative F)
    (fun j => R.finTraceDual j) (fun _ _ a b => scalarTraceForm_comp_comm k a b)
    (fun a b c => R.isDualPair_cutoff (hN a b c))
    (fun y y' h => Reps.finLabel_separates hγ y y' h)
    (fun j => Graded.tr_id_ne_zero (Graded.isLabelFamily_label R.isRepresentative F) hγ j)
    (fun a b c i i' hi hi' => ⟨(R.isStateBases_model hN).tr_comp a b c i hi i' hi',
      ((R.isStateBases_model hN).tr_comp a b c i' hi' i hi).trans (by simp [eq_comm])⟩)
    (B_eq_zero_of_notMem R) (R.covers_inv hinv) hT
    (fun a b => Graded.covers_label R.isRepresentative F (hTF a b)) f

omit hN in
/-- **Some finite set of degrees** closed under inverses holds given degrees and, as every larger
one, covers a level of coupons inside a rim, whatever the labels of these degrees. -/
theorem exists_degrees_model {κ : Type*} [Finite κ] (T : κ → Fin 4 → Fin 4 → G) (E : Finset G)
    {ι : Type} {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
    (dh dl : ι → G) (r' : RimLabels G) (segs : List (Fin M ⊕ (G × ι))) :
    ∃ F : Finset G, E ⊆ F ∧ (1 : G) ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧ (∀ q a b, T q a b ∈ F) ∧
      ∀ ⦃F' : Finset G⦄, F ⊆ F' → ∀ (hi lo : ι → R.FinLabel F') (r : RimLabels (R.FinLabel F')),
        (∀ c, Graded.labelDeg F' (hi c) = dh c) → (∀ c, Graded.labelDeg F' (lo c) = dl c) →
        Graded.labelDeg F' r.leftSide = r'.leftSide →
        Graded.labelDeg F' r.bottomLeft = r'.bottomLeft →
        Graded.labelDeg F' r.bottomRight = r'.bottomRight →
        Graded.labelDeg F' r.rightSide = r'.rightSide →
        Graded.labelDeg F' r.topRight = r'.topRight →
        IsLevelCovered inputs outputs shift (Graded.labelDeg F') (Graded.label R.S F') γ hi lo
          segs r := by
  obtain ⟨L, hL, hcov⟩ :=
    exists_degrees_isLevelCovered.{u, v, w', w'} (γ := γ) inputs outputs shift dh dl r' segs
  have hT : (Set.range fun p : κ × Fin 4 × Fin 4 => T p.1 p.2.1 p.2.2).Finite :=
    Set.finite_range _
  let H : Finset G := E ∪ hL.toFinset ∪ hT.toFinset ∪ {1}
  refine ⟨H ∪ H.image (·⁻¹), fun g hg => by simp [H, hg], by simp [H], fun g hg => ?_,
    fun q a b => ?_, fun F' hF hi lo r hh hl e₁ e₂ e₃ e₄ e₅ => ?_⟩
  · rcases Finset.mem_union.1 hg with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_left _ (by simp [H])
  · exact hcov _ _ hi lo r hh hl e₁ e₂ e₃ e₄ e₅ fun g hg =>
      Graded.covers_label R.isRepresentative F' (hF (Finset.mem_union_left _ (by simp [H, hg])))

end FieldTheoryResults.CouponRows

end
