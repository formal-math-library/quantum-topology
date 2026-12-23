/-
Graded bases from bases of a direct sum, and their orientations.
-/
import Canon.Lemmas.HomologyOrientation.Positive
import Mathlib.Algebra.BigOperators.Fin

/-!
# Graded bases of total homology

A basis of a direct sum made of homogeneous vectors splits into bases of the summands.  Listing
the vectors of a graded basis by increasing degree does not depend on the number of degrees
listed, and two graded bases that correspond to equally oriented bases of an isomorphic space
determine the same homology orientation.

## Main results

* `Canon.exists_gradedBasis`: the bases of the summands.
* `Canon.exists_degreeListing`: the listing by increasing degree.
* `AlgebraicTopology.HomologyOrientation.IsPositive.of_orientation_eq`: the comparison.
-/

noncomputable section

universe u

open DirectSum Module

namespace Canon

variable {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

/-- A basis of a direct sum formed by homogeneous vectors gives bases of the summands. -/
theorem exists_gradedBasis {ι : Type} (B : Basis ι ℝ (⨁ i, V i))
    {k : ℕ → ℕ} (ε : (Σ i, Fin (k i)) ≃ ι) (v : ∀ i, Fin (k i) → V i)
    (hv : ∀ i j, B (ε ⟨i, j⟩) = DirectSum.of V i (v i j)) :
    ∃ h : ∀ i, Basis (Fin (k i)) ℝ (V i), ∀ i j, h i j = v i j := by
  classical
  have hli : ∀ i, LinearIndependent ℝ (v i) := fun i => by
    refine LinearIndependent.of_comp (DirectSum.lof ℝ ℕ V i) ?_
    have h := B.linearIndependent.comp (fun j : Fin (k i) => ε ⟨i, j⟩)
      (ε.injective.comp sigma_mk_injective)
    have e : ⇑B ∘ (fun j : Fin (k i) => ε ⟨i, j⟩) = ⇑(DirectSum.lof ℝ ℕ V i) ∘ v i :=
      funext fun j => (hv i j).trans (DirectSum.lof_eq_of ℝ _ _ i _).symm
    rwa [e] at h
  have hspan : ∀ i, ⊤ ≤ Submodule.span ℝ (Set.range (v i)) := fun i x _ => by
    have hB : DirectSum.lof ℝ ℕ V i x ∈ Submodule.span ℝ (Set.range B) := B.mem_span _
    have h := Submodule.mem_map_of_mem (f := DirectSum.component ℝ ℕ V i) hB
    rw [DirectSum.component.lof_self, Submodule.map_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro y ⟨z, ⟨a, rfl⟩, rfl⟩
    obtain ⟨⟨i', j⟩, rfl⟩ := ε.surjective a
    rw [hv, ← DirectSum.lof_eq_of ℝ]
    rcases eq_or_ne i' i with rfl | hne
    · rw [DirectSum.component.lof_self]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [DirectSum.component.of, dif_neg hne]
      exact zero_mem _
  exact ⟨fun i => Basis.mk (hli i) (hspan i), fun i j => Basis.mk_apply _ _ j⟩

/-- The listing of the pairs of a degree and a place by increasing degree: it is the one of
`finSigmaFinEquiv` for every bound on the degrees. -/
theorem exists_degreeListing {k : ℕ → ℕ} {m N : ℕ} (hk : ∀ i, m < i → k i = 0)
    (hN : ∑ i : Fin (m + 1), k i = N) :
    ∃ ε : (Σ i : ℕ, Fin (k i)) ≃ Fin N,
      (∀ i j, (ε ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, k l + j) ∧
      ∀ (i : Fin (m + 1)) (j : Fin (k i)),
        ε ⟨i, j⟩ = finCongr hN (finSigmaFinEquiv ⟨i, j⟩) := by
  let e₀ : (Σ i : Fin (m + 1), Fin (k i)) ≃ Σ i : ℕ, Fin (k i) :=
    Equiv.ofBijective (fun x => ⟨x.1, x.2⟩) ⟨by
      rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ hij
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hij
      obtain rfl : i = i' := h1
      exact Sigma.ext rfl h2, fun x => by
      by_cases hx : x.1 < m + 1
      · exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩
      · exact (Fin.cast (hk x.1 (by omega)) x.2).elim0⟩
  have h₂ : ∀ (i : Fin (m + 1)) (j : Fin (k i)),
      (e₀.symm.trans ((finSigmaFinEquiv (n := fun i : Fin (m + 1) => k i)).trans (finCongr hN)))
        ⟨i, j⟩ = finCongr hN (finSigmaFinEquiv ⟨i, j⟩) := fun i j => by
    show finCongr hN (finSigmaFinEquiv (e₀.symm (e₀ ⟨i, j⟩))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨_, fun i j => ?_, h₂⟩
  have hi : i < m + 1 := by
    by_contra h
    exact (Fin.cast (hk i (by omega)) j).elim0
  have h := h₂ ⟨i, hi⟩ j
  rw [h, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  exact congrArg (· + (j : ℕ)) (Fin.sum_univ_eq_sum_range k i)

end Canon

namespace AlgebraicTopology.HomologyOrientation

open CategoryTheory

/-- Two graded bases that correspond, with the same listing, to bases of one orientation of an
isomorphic space determine the same homology orientation. -/
theorem IsPositive.of_orientation_eq {X : Type u} [TopologicalSpace X] {k : ℕ → ℕ}
    {h h' : ∀ i, Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    {ω : HomologyOrientation X} (hω : ω.IsPositive h) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ε : (Σ i : ℕ, Fin (k i)) ≃ ι) {W : Type} [AddCommGroup W] [Module ℝ W]
    (b b' : Basis ι ℝ W)
    (L : W ≃ₗ[ℝ] ⨁ i, (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (hb : ∀ i j, L (b (ε ⟨i, j⟩)) = DirectSum.of (fun i =>
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))) i (h i j))
    (hb' : ∀ i j, L (b' (ε ⟨i, j⟩)) = DirectSum.of (fun i =>
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))) i (h' i j))
    (ho : b.orientation = b'.orientation) : ω.IsPositive h' := by
  classical
  let _ : Fintype (Σ i : ℕ, Fin (k i)) := Fintype.ofEquiv ι ε.symm
  rw [IsPositive.iff_det_pos hω]
  have e1 : DFinsupp.basis h = (b.map L).reindex ε.symm := Basis.eq_of_apply_eq fun ⟨i, j⟩ => by
    rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply, hb, dfinsuppBasis_apply]
    rfl
  have e2 : ⇑(DFinsupp.basis h') = L ∘ b' ∘ ε := funext fun ⟨i, j⟩ => by
    rw [Function.comp_apply, Function.comp_apply, hb', dfinsuppBasis_apply]
    rfl
  rw [e1, e2, Basis.det_reindex, Basis.det_map]
  rw [show ⇑L.symm ∘ (⇑L ∘ ⇑b' ∘ ⇑ε) ∘ ⇑ε.symm = ⇑b' from funext fun a => by simp]
  exact (Basis.orientation_eq_iff_det_pos b b').1 ho

end AlgebraicTopology.HomologyOrientation
