/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.SweepFlip
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# The hypotheses of a sweep for the representatives

A flip or a triangle sees finitely many degrees only, and over these the representatives cut off
at a bound on the ranks are a label family with dual pairs.  So the weights of the representatives
undo flips and have triangles on every label, in all degrees.

## Main results

* `HQFT.StateSum.Reps.isFlipUndone`, `HQFT.StateSum.Reps.hasTriangles`.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork
open scoped Classical

universe u u₁ v₁ w

noncomputable section

namespace HQFT.StateSum.Reps

open _root_.StateSum

variable {k : Type u} [Field k] {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) (R : Reps k γ)

/-- The states of the model below the rank, as states of the representatives. -/
theorem sum_filter_rank {F : Finset G} {N : ℕ}
    (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
    (a b c : R.FinLabel F) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N =>
        (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c)), f i =
      ∑ i ∈ Finset.range (R.rank (R.incl F a) (R.incl F b) (R.incl F c)), f i :=
  Finset.sum_bij (fun i _ => (i : ℕ))
    (fun _ hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun _ hi => ⟨⟨_, (Finset.mem_range.1 hi).trans_le (hN a b c)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi⟩, rfl⟩)
    fun _ _ => rfl

/-- The labels of one degree of the model are those of the representatives. -/
theorem sum_filter_degree {F : Finset G} {g : G} (hg : g ∈ F) {M : Type*} [AddCommMonoid M]
    (f : R.Label → M) :
    ∑ j ∈ Finset.univ.filter (fun j : R.FinLabel F => Graded.labelDeg F j = g), f (R.incl F j) =
      ∑ j ∈ R.labelsOfDegree g, f j :=
  Finset.sum_bij (fun j _ => R.incl F j)
    (fun j hj => R.mem_labelsOfDegree.2 (Finset.mem_filter.1 hj).2)
    (fun _ _ _ _ e => R.incl_injective F e)
    (fun j hj => by
      obtain ⟨j', rfl⟩ := R.exists_incl_eq F (j := j) (R.mem_labelsOfDegree.1 hj ▸ hg)
      exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, R.mem_labelsOfDegree.1 hj⟩, rfl⟩)
    fun _ _ => rfl

include hγ

/-- **The representatives undo flips.** -/
theorem isFlipUndone :
    FieldTheoryResults.RimSystem.IsFlipUndone R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight Set.univ := by
  intro P M hM _ e02 he02 e12 he12 e13 he13 e03 he03 x hx x' hx' s hs t ht s' hs' t' ht'
  obtain ⟨F, hF⟩ : ∃ F : Finset G, F = Finset.univ.image fun p : Fin 4 × Fin 4 => M p.1 p.2 :=
    ⟨_, rfl⟩
  have hmem : ∀ a b, M a b ∈ F := fun a b =>
    hF ▸ Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
  have hinv : ∀ g ∈ F, g⁻¹ ∈ F := fun g hg => by
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 (hF ▸ hg)
    have h₁ : M a a = 1 := mul_eq_left.1 (hM a a a).symm
    rw [show (M a b)⁻¹ = M b a from
      inv_eq_of_mul_eq_one_right ((hM a b a).symm.trans h₁)]
    exact hmem b a
  have lift : ∀ {j : R.Label} {a b : Fin 4}, j ∈ R.labelsOfDegree (M a b) →
      ∃ j', R.incl F j' = j := fun {j a b} hj =>
    R.exists_incl_eq F (R.mem_labelsOfDegree.1 hj ▸ hmem a b)
  obtain ⟨e02, rfl⟩ := lift he02
  obtain ⟨e12, rfl⟩ := lift he12
  obtain ⟨e13, rfl⟩ := lift he13
  obtain ⟨e03, rfl⟩ := lift he03
  obtain ⟨x, rfl⟩ := lift hx
  obtain ⟨x', rfl⟩ := lift hx'
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  rw [Finset.mem_range] at hs ht hs' ht'
  have key := (Graded.isLabelFamily_label R.isRepresentative F).isFlipUndone
    (fun j => R.finTraceDual j) (fun X Y f g => scalarTraceForm_comp_comm k f g)
    (fun a b c => R.isDualPair_cutoff (hN a b c))
    (fun y y' h => finLabel_separates hγ y y' h)
    (fun j => Graded.tr_id_ne_zero (Graded.isLabelFamily_label R.isRepresentative F) hγ j)
    (st := fun a b c => Finset.univ.filter fun i : Fin N =>
      (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
    (fun a b c i i' hi hi' => ⟨(R.isStateBases_model hN).tr_comp a b c i hi i' hi',
      ((R.isStateBases_model hN).tr_comp a b c i' hi' i hi).trans (by simp [eq_comm])⟩)
    (fun a b c i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact ⟨R.B_eq_zero _ _ _ _ hi, R.B'_eq_zero _ _ _ _ hi⟩)
    (R.covers_inv hinv) (F : Set G)
    (fun g hg => Graded.covers_label R.isRepresentative F hg) P M hM hmem
  have col : ∀ {a b : Fin 4} {j : R.FinLabel F}, R.incl F j ∈ R.labelsOfDegree (M a b) →
      j ∈ Finset.univ.filter fun j => Graded.labelDeg F j = M a b := fun hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, R.mem_labelsOfDegree.1 hj⟩
  have sts : ∀ {a b c : R.FinLabel F} {i : ℕ}
      (hi : i < R.rank (R.incl F a) (R.incl F b) (R.incl F c)),
      (⟨i, hi.trans_le (hN a b c)⟩ : Fin N) ∈ Finset.univ.filter fun i : Fin N =>
        (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c) := fun hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have main := key e02 (col he02) e12 (col he12) e13 (col he13) e03 (col he03) x (col hx) x'
    (col hx') _ (sts hs) _ (sts ht) _ (sts hs') _ (sts ht')
  rw [← R.sum_filter_degree (hmem 3 2)]
  refine Eq.trans ?_ (main.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
      (R.weight_eq_scalarTraceForm (R.incl F j)) ?_
    rw [← R.sum_filter_rank hN]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← R.sum_filter_rank hN]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases P <;> simp only [if_true, if_false, Bool.false_eq_true]
    all_goals
      exact congrArg₂ (· * ·) (Eq.symm (by first | exact R.model_gp hN .. | exact R.model_gn hN ..))
        (Eq.symm (by first | exact R.model_gp hN .. | exact R.model_gn hN ..))
  · by_cases h : x = x' ∧ s = s' ∧ t = t'
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, R.weight_eq_scalarTraceForm]
      rfl
    · rw [if_neg fun h' => h ⟨h'.1, congrArg Fin.val h'.2.1, congrArg Fin.val h'.2.2⟩,
        if_neg fun h' => h ⟨R.incl_injective F h'.1, h'.2⟩]

/-- **The representatives have triangles on every label.** -/
theorem hasTriangles :
    FieldTheoryResults.RimSystem.HasTriangles R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) Set.univ := by
  intro g h _ _ x hx
  obtain ⟨F, hF⟩ : ∃ F : Finset G, F = {g, h, g * h} := ⟨_, rfl⟩
  have hh : h ∈ F := by simp [hF]
  obtain ⟨x, rfl⟩ := R.exists_incl_eq F (R.mem_labelsOfDegree.1 hx ▸ hh)
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  obtain ⟨z, hz, y, hy, i, hi⟩ :=
    (Graded.isLabelFamily_label R.isRepresentative F).hasTriangles hγ
      (fun a b c => R.isDualPair_cutoff (hN a b c))
      (st := fun a b c => Finset.univ.filter fun i : Fin N =>
        (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
      (fun a b c i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact ⟨R.B_eq_zero _ _ _ _ hi, R.B'_eq_zero _ _ _ _ hi⟩)
      (F : Set G) (fun g hg => Graded.covers_label R.isRepresentative F hg)
      g h (show g ∈ F by simp [hF]) (show g * h ∈ F by simp [hF]) x
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, R.mem_labelsOfDegree.1 hx⟩)
  exact ⟨R.incl F z, R.mem_labelsOfDegree.2 (Finset.mem_filter.1 hz).2, R.incl F y,
    R.mem_labelsOfDegree.2 (Finset.mem_filter.1 hy).2, i,
    Finset.mem_range.2 (Finset.mem_filter.1 hi).2⟩

end HQFT.StateSum.Reps

end
