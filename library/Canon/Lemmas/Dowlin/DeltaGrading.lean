/-
The δ-graded dimensions of tilde and hat grid homology, and Dowlin's results from their bound.
-/
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.Homology.SyntheticSpectralSequence

/-!
# `δ`-gradings of tilde and hat grid homology

On the tilde complex every factor of a two-dimensional space that the hat homology acquires has
`δ`-grading `2 M - 2 A = 0`, so in every `δ`-grading the tilde homology of a grid diagram of a
knot of grid number `n` is `2 ^ (n - 1)` times as large as the hat homology; and the hat homology
over `ℚ` in each `δ`-grading depends on the knot alone.  So a bound on the tilde homology of one
grid diagram by `2 ^ (n - 1)` times a number, in every `δ`-grading up to one shift, bounds the hat
homology of every grid diagram by that number.

## Main results

* `KnotFloer.finrank_deltaGraded_gridHomology_univ`: tilde against hat.
* `KnotFloer.finrank_deltaGraded_gridHomology_eq_of_presents`: independence of the diagram.
* `KnotFloer.finrank_deltaGraded_le_of_tilde_bound`: the bound passed on to every grid.
-/

open scoped Manifold DirectSum

namespace KnotFloer

open Finset

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n n' : ℕ}
  {G : Grid.Diagram n} {G' : Grid.Diagram n'}

/-- The dimension of a finite-dimensional direct sum is the sum of the dimensions. -/
theorem finrank_directSum_eq_finsum {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] [Module.Finite ℚ (⨁ i, M i)] :
    Module.finrank ℚ (⨁ i, M i) = ∑ᶠ i, Module.finrank ℚ (M i) := by
  have := SyntheticSpectralSequence.finite_summand ℚ M
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton ℚ M
  rw [Module.finrank_directSum_of_subsingleton M t ht]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  by_contra hit
  exact hi (haveI := ht i (by simpa using hit); Module.finrank_zero_of_subsingleton)

/-- In each `δ`-grading the tilde and the hat homology of a grid diagram of a knot are finite. -/
theorem finite_deltaGraded_gridHomology (hG : G.Presents K) (S : Grid.SignAssignment n)
    (Z : Finset (Fin n)) (hZ : ∀ (d : ℤ) (a : ℚ),
      Module.finrank ℚ (G.gridHomology ℚ S.sign Z d fun _ => a) ≠ 0 →
        ∃ x : Equiv.Perm (Fin n), G.maslov x = d ∧ G.alexander x = fun _ => a) (δ : ℤ) :
    Module.Finite ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
      G.gridHomology ℚ S.sign Z MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have : ∀ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
      Module.Finite ℚ (G.gridHomology ℚ S.sign Z MA.1.1 fun _ => (MA.1.2 : ℚ)) := fun MA =>
    G.finite_gridHomology ℚ S.sign Z _ _
  refine Grid.finite_directSum_of_finite_nontrivial (R := ℚ) _ ?_
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (Set.finite_range fun x : Equiv.Perm (Fin (m + 2)) =>
    ((G.maslov x, ⌊G.alexander x (G.comp 0)⌋) : ℤ × ℤ)).subset ?_
  rintro _ ⟨MA, hMA, rfl⟩
  have : Nontrivial (G.gridHomology ℚ S.sign Z MA.1.1 fun _ => (MA.1.2 : ℚ)) := hMA
  obtain ⟨x, hM, hA⟩ := hZ MA.1.1 MA.1.2 (Module.finrank_pos (R := ℚ)).ne'
  exact ⟨x, Prod.ext hM (by simp [hA])⟩

/-- The hat homology of a grid diagram of a knot in one `δ`-grading is finite-dimensional. -/
theorem finite_deltaGraded_gridHomology_singleton (hG : G.Presents K) (S : Grid.SignAssignment n)
    (c : Fin n) (δ : ℤ) :
    Module.Finite ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
      G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) :=
  finite_deltaGraded_gridHomology hG S _
    (GridConcordance.exists_maslov_eq_of_finrank_singleton_ne_zero ℚ G hG.comp_eq
      (S.isSignFunction ℚ) c) δ

/-- The tilde homology of a grid diagram of a knot in one `δ`-grading is finite-dimensional. -/
theorem finite_deltaGraded_gridHomology_univ (hG : G.Presents K) (S : Grid.SignAssignment n)
    (δ : ℤ) :
    Module.Finite ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
      G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  refine finite_deltaGraded_gridHomology hG S _ (fun d a h => ?_) δ
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((GridConcordance.finrank_gridHomology_univ_eq_sum_choose ℚ G hG.comp_eq (S.isSignFunction ℚ)
      0 d a).symm.trans_ne h)
  by_contra hno
  have h0 : Module.finrank ℚ (G.gradedPiece ℚ univ d fun _ => a) ≠ 0 := by
    have := GridConcordance.finrank_gridHomology_add_rank_add_rank G ℚ (S.isSignFunction ℚ) univ d
      fun _ => a
    omega
  rw [G.finrank_gradedPiece_univ] at h0
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_ne_zero.1 h0).1
  rw [Prod.mk.injEq, neg_inj] at hx
  exact hno ⟨x, hx⟩

/-- **Tilde against hat in one `δ`-grading.** For a grid diagram of a knot of grid number `n`,
in every `δ`-grading the tilde homology over `ℚ` has `2 ^ (n - 1)` times the dimension of the
hat homology. -/
theorem finrank_deltaGraded_gridHomology_univ (hG : G.Presents K) (S : Grid.SignAssignment n)
    (c : Fin n) (δ : ℤ) :
    Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) =
      2 ^ (n - 1) * Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  have := finite_deltaGraded_gridHomology_singleton hG S c δ
  have := finite_deltaGraded_gridHomology_univ hG S δ
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  rw [finrank_directSum_eq_finsum, finrank_directSum_eq_finsum]
  let F : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} → ℕ := fun MA =>
    Module.finrank ℚ (G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ))
  let τ : ℕ → {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} ≃
      {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} := fun j =>
    ((Equiv.addRight ((j : ℤ), (j : ℤ))).subtypeEquiv fun MA => by
      simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
      omega)
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton ℚ
    (fun MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} =>
      G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ))
  have hF : (Function.support F).Finite := t.finite_toSet.subset fun i hi => by
    by_contra hit
    exact hi (haveI := ht i (by simpa using hit); Module.finrank_zero_of_subsingleton)
  calc ∑ᶠ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        Module.finrank ℚ (G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ))
      = ∑ᶠ MA, ∑ j ∈ range (m + 2), (m + 1).choose j * F (τ j MA) := finsum_congr fun MA => by
        rw [GridConcordance.finrank_gridHomology_univ_eq_sum_choose ℚ G hG.comp_eq
          (S.isSignFunction ℚ) c]
        refine sum_congr rfl fun j _ => congrArg _ ?_
        exact GridConcordance.finrank_gridHomology_congr _ _ _ rfl (by simp [τ])
    _ = ∑ j ∈ range (m + 2), ∑ᶠ MA, (m + 1).choose j * F (τ j MA) := by
        refine finsum_sum_comm _ _ fun j _ => ?_
        exact (hF.preimage (τ j).injective.injOn).subset fun MA h => right_ne_zero_of_mul h
    _ = ∑ j ∈ range (m + 2), (m + 1).choose j * ∑ᶠ MA, F MA := sum_congr rfl fun j _ => by
        rw [← mul_finsum, finsum_comp_equiv (τ j)]
    _ = 2 ^ (m + 2 - 1) * ∑ᶠ MA, F MA := by
        rw [← sum_mul, Nat.sum_range_choose]
        rfl

/-- The hat homology over `ℚ` in each `δ`-grading depends on the knot alone. -/
theorem finrank_deltaGraded_gridHomology_eq_of_presents (hG : G.Presents K)
    (hG' : G'.Presents K) (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n') (c : Fin n)
    (c' : Fin n') (δ : ℤ) :
    Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) =
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G'.gridHomology ℚ S'.sign {c'} MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  have := finite_deltaGraded_gridHomology_singleton hG S c δ
  have := finite_deltaGraded_gridHomology_singleton hG' S' c' δ
  rw [finrank_directSum_eq_finsum, finrank_directSum_eq_finsum]
  exact finsum_congr fun MA =>
    GridConcordance.finrank_gridHomology_rat_eq_of_presents hG hG' S S' c c' _ _

/-- A bound on the tilde homology of one grid diagram of a knot in every `δ`-grading bounds the
hat homology of every grid diagram of the knot. -/
theorem finrank_deltaGraded_le_of_tilde_bound (hG : G.Presents K) (hG' : G'.Presents K)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n') (c' : Fin n') (s : ℤ) (b : ℤ → ℕ)
    (h : ∀ δ : ℤ, Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
      G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤ 2 ^ (n - 1) * b δ) (δ : ℤ) :
    Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
      G'.gridHomology ℚ S'.sign {c'} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤ b δ := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have h1 := h δ
  rw [finrank_deltaGraded_gridHomology_univ hG S 0,
    finrank_deltaGraded_gridHomology_eq_of_presents hG hG' S S' 0 c'] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

end KnotFloer
